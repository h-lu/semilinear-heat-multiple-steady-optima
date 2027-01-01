module

public import HeatProof.Peak

/-!
# Uniform estimates on the state, local cost and dependence on the initial condition
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

theorem Model.bounded_actions (hp : Model P) (R E : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g}, ‖x‖ ≤ R → Heat P T x u y →
        cost P T u y - value P T x ≤ E →
        ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
          action P u y a b ≤ C + (b-a)*running P 0 0 := by
  obtain ⟨S,_,hZ,hS⟩ := hp.bounded_states R E
  refine ⟨max 0 (E + 12*replayFactor P*S*S),le_max_left _ _,?_⟩
  intro T x u y hx hy he a b ha hab hb
  have hs := hS hx hy he
  have hd := hy.delete hp hs hZ he ha hab hb (hs _ ⟨ha,hab.trans hb⟩)
    (Or.inr (hs _ ⟨ha.trans hab,hb⟩))
  exact hd.trans (by rw [add_right_comm]; exact add_le_add_left (le_max_right _ _) _)

theorem Model.window_bound (hp : Model P) (R E L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g}, ‖x‖ ≤ R → Heat P T x u y →
        cost P T u y - value P T x ≤ E →
        ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → b-a ≤ L → action P u y a b ≤ C := by
  obtain ⟨C,h₀,hC⟩ := hp.bounded_actions R E
  refine ⟨max 0 (C + L*running P 0 0),le_max_left _ _,?_⟩
  intro T x u y hx hy he a b ha hab hb hl
  exact (hC hx hy he ha hab hb).trans ((add_le_add_right (mul_le_mul_of_nonneg_right
    hl (hp.running_nonneg 0 0)) _).trans (le_max_right _ _))

theorem Model.optimal_bound (hp : Model P) (R : ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      ‖x‖ ≤ R → Optimal P T x u y → StateBound y T S := by
  obtain ⟨S,h₁,_,hS⟩ := hp.bounded_states R 0
  exact ⟨S,zero_le_one.trans h₁,fun hx hy => hS hx hy.1 (sub_nonpos.mpr hy.cost_eq.le)⟩

theorem Model.value_nonneg (hp : Model P) (hT : 0 ≤ T) (x : H g) : 0 ≤ value P T x := by
  obtain ⟨u,y,_,he⟩ := hp.optimal_exists hT x
  exact (hp.cost_nonneg T u y).trans he.le

theorem Model.value_mono (hp : Model P) (hs : 0 ≤ s) (ht : s ≤ t) (x : H g) :
    value P s x ≤ value P t x := by
  obtain ⟨u,y,hy,he⟩ := hp.optimal_exists (hs.trans ht) x
  exact ((hy.1.restrict hp.geometry hs ht).value_le hp).trans
    ((hy.1.action_mono hp le_rfl hs ht le_rfl).trans he.le)

theorem Heat.replay_upper (hy : Heat P T x u y) (hz : Heat P T c u z) (hp : Model P)
    (hs : StateBound y T S) (hd : dist x c ≤ D) :
    cost P T u z ≤ cost P T u y + replayFactor P * (S + ‖target hp‖ + D) * dist x c := by
  have h := hy.replay hz hp hs hd
  rw [abs_sub_comm] at h
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)

theorem Model.value_lipschitz (hp : Model P) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : ℝ} {x c : H g}, 0 ≤ T → ‖x‖ ≤ R → ‖c‖ ≤ R →
      |value P T x - value P T c| ≤ K * dist x c := by
  obtain ⟨S,h₀,hS⟩ := hp.optimal_bound R
  let K := replayFactor P * (S + ‖target hp‖ + 2*R)
  have hi {T : ℝ} {x c : H g} (ht : 0 ≤ T) (hx : ‖x‖ ≤ R) (hc : ‖c‖ ≤ R) :
      value P T c - value P T x ≤ K * dist x c := by
    obtain ⟨u,y,hy,he⟩ := hp.optimal_exists ht x
    obtain ⟨z,hz,_⟩ := hp.heat_exists ht c hy.1.2.1
    have hd : dist x c ≤ 2*R :=
      (dist_le_norm_add_norm _ _).trans (by linarith only [hx,hc])
    rw [← he]
    exact sub_le_iff_le_add'.mpr ((hz.value_le hp).trans (hy.1.replay_upper hz hp (hS hx hy) hd))
  refine ⟨K,mul_nonneg hp.factor_pos.le (by positivity),fun ht hx hc => abs_sub_le_iff.mpr ⟨?_,
    hi ht hx hc⟩⟩
  rw [dist_comm]
  exact hi ht hc hx

end HeatSelection
