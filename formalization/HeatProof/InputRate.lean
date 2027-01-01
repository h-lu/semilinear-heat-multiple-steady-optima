module

public import HeatProof.ShortChange

/-!
# Bounding the instantaneous effort of exact minimizers uniformly in time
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

theorem Optimal.rate (hy : Optimal P T x u y) (hp : Model P)
    (hs : StateBound y T S)
    (hl : ∀ {t : ℝ} {x c : H g}, 0 ≤ t → ‖x‖ ≤ S → ‖c‖ ≤ S →
      |value P t x - value P t c| ≤ L * dist x c) (hL : 0 ≤ L) (ht : t ∈ Icc 0 T) :
    cost P t u y ≤ (2*zeroRate hp S + 8*L^2)*t := by
  obtain ⟨z,hz,_⟩ := hp.heat_exists ht.1 x (u := fun _ => 0) MemLp.zero
  have h₀ := hs 0 (left_mem_Icc.mpr hy.1.1)
  rw [hy.1.2.2.2.1] at h₀
  have h₁ := hz.join_value hp (sub_nonneg.mpr ht.2)
  rw [add_sub_cancel,hy.split_value hp ht] at h₁
  have hz' := hz.nonexpansive ((Steady.zero hp).heat hp.geometry ht.1) hp (right_mem_Icc.mpr ht.1)
  simp only [dist_zero_right] at hz'
  have h₂ := hl (sub_nonneg.mpr ht.2) (hz'.trans h₀) (hs t ht)
  rw [dist_comm] at h₂
  have hw := hy.1.restrict hp.geometry ht.1 ht.2
  have h₃ := hw.short_change hz hp
  simp only [sub_zero] at h₃
  have h₄ := (le_trans (le_abs_self _) h₂).trans (mul_le_mul_of_nonneg_left h₃ hL)
  linarith only [h₁,h₄,hz.zero_rate hp h₀,hw.norm_cost hp L]

theorem Model.action_rate (hp : Model P) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g}, ‖x‖ ≤ R → Optimal P T x u y →
      ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → action P u y a b ≤ C*(b-a) := by
  obtain ⟨S,hS,hs⟩ := hp.optimal_bound R
  obtain ⟨L,hL,hl⟩ := hp.value_lipschitz S hS
  have h₀ := hp.beta_pos
  refine ⟨2*zeroRate hp S + 8*L^2,by unfold zeroRate; positivity,?_⟩
  intro T x u y hx hy a b ha hab hb
  have ht := hab.trans hb
  have ho := hy.tail hp ha ht
  rw [← part_cost]
  exact ho.rate hp ((hs hx hy).part ha ht le_rfl) hl hL
    ⟨sub_nonneg.mpr hab,sub_le_sub_right hb _⟩

theorem density_le_of_interval {f : ℝ → ℝ} (ht : 0 ≤ T) (hi : Integrable f (dt 0 T))
    (h₀ : ∀ r, 0 ≤ f r) (hM : 0 ≤ M)
    (h : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → (∫ r, f r ∂dt a b) ≤ M*(b-a)) :
    ∀ᵐ r ∂dt 0 T, f r ≤ M := by
  let F (r : ℝ) := ∫ t, f t ∂dt 0 r
  have hp : Primitive 0 T F f := ⟨hi,fun _ _ => by simp [F,dt_same]⟩
  have h₁ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      dist (F b) (F a) ≤ M*dist b a := by
    have he : F a + (∫ r, f r ∂dt a b) = F b :=
      dt_integral_add ha hab (hi.mono_measure (dt_mono le_rfl hb))
    rw [Real.dist_eq,Real.dist_eq,← he,add_sub_cancel_left,
      abs_of_nonneg (integral_nonneg h₀),abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h ha hab hb
  have hl : LipschitzOnWith ⟨M,hM⟩ F (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun r hr s hs => ?_
    rcases le_total r s with h|h
    · rw [dist_comm,dist_comm r]
      exact h₁ hr.1 h hs.2
    exact h₁ hs.1 h hr.2
  filter_upwards [hp.hasDeriv ht,dt_ae 0 T] with r hr hr'
  have hd := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hr'.1 hr'.2) hl
  rw [hr.deriv,Real.norm_eq_abs,abs_of_nonneg (h₀ r)] at hd
  exact hd

theorem Model.optimal_input_bound (hp : Model P) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      ‖x‖ ≤ R → Optimal P T x u y → ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M := by
  obtain ⟨C,hC,h⟩ := hp.action_rate R
  refine ⟨Real.sqrt (2*C),by positivity,fun hx hy => ?_⟩
  have hd := density_le_of_interval hy.1.1 (hy.1.running_integrable hp)
    (fun _ => hp.running_nonneg _ _) hC (h hx hy)
  filter_upwards [hd] with r hr using Real.le_sqrt_of_sq_le
    ((div_le_iff₀' two_pos).mp ((hp.running_effort _ _).trans hr))

end HeatSelection
