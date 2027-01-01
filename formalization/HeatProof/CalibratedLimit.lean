module

public import HeatProof.Continuation

/-!
# Exact calibration from vanishing defects on a fixed window
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R D E M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}

variable {X : ℕ → H g} {V : ℕ → Input g} {Y : ℕ → Path g} {d : ℕ → ℝ}

theorem ValueLimit.calibrated_subseq (hl : ValueLimit P W) (hp : Model P)
    (hy : ∀ n, Heat P T (X n) (V n) (Y n)) (hx : Tendsto X atTop (𝓝 x))
    (hc : ∀ n, cost P T (V n) (Y n) ≤ C) (hd : Tendsto d atTop (𝓝 0))
    (he : ∀ n, defect P W (V n) (Y n) 0 T ≤ d n) :
    ∃ u y, Calibrated P W T x u y ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (Y ∘ σ) y atTop (Icc 0 T) := by
  obtain ⟨b,y,h,σ,hσ,hw,hu⟩ := Heat.cost_subseq hp hy hx hc
  have hr := hu.tendsto_at (right_mem_Icc.mpr h.1)
  have hm := hl.excess_limit hp (Durs := fun _ => T) (X := X ∘ σ)
    (V := V ∘ σ) (Y := Y ∘ σ) (fun n => hy (σ n)) (hx.comp hσ.tendsto_atTop) hr
    (hd.comp hσ.tendsto_atTop) (fun n => he _)
  have hh := hm.add_const (rho P*T)
  simp only [excess,sub_add_cancel] at hh
  have hi := (Heat.limit_cost (X := X ∘ σ) (V := V ∘ σ)
    hp (fun n => hy (σ n)) h hw hu hh).1
  refine ⟨_,y,⟨h,le_antisymm ?_ (hl.domination hp h)⟩,σ,hσ,hu⟩
  unfold excess
  linarith only [hi]

theorem ValueLimit.optimal_subseq (hl : ValueLimit P W) (hp : Model P)
    (ht : 0 ≤ T) (x : H g) :
    ∃ u y, Calibrated P W T x u y ∧ ∃ (D : ℕ → ℝ) (V : ℕ → Input g) (Y : ℕ → Path g),
      Tendsto D atTop atTop ∧ (∀ n, T ≤ D n ∧ Optimal P (D n) x (V n) (Y n)) ∧
      TendstoUniformlyOn Y y atTop (Icc 0 T) := by
  let D (n : ℕ) := T+n
  have hD (n) : T ≤ D n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have ht' : Tendsto D atTop atTop := tendsto_atTop_add_const_left _ T
    tendsto_natCast_atTop_atTop
  choose V Y ho _ using fun n => hp.optimal_exists (ht.trans (hD n)) x
  have hy n := (ho n).1.restrict hp.geometry ht (hD n)
  obtain ⟨C,_,hc⟩ := hp.bounded_actions ‖x‖ 0
  have hi (n) := hc le_rfl (ho n).1 (sub_nonpos.mpr (ho n).cost_eq.le)
    le_rfl ht (hD n)
  let d n := defect P W (V n) (Y n) 0 T
  have hd : Tendsto d atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro r hr
      exact Eventually.of_forall fun n =>
        hr.trans_le ((hy n).defect_nonneg hp hl le_rfl ht le_rfl)
    intro r hr
    obtain ⟨L,_,hL⟩ := hl.small_defect hp ‖x‖ (half_pos hr)
    filter_upwards [ht'.eventually (eventually_ge_atTop (T+L))] with n hn
    exact (hL le_rfl (ho n) le_rfl ht hn).trans_lt (half_lt_self hr)
  obtain ⟨u,y,h,σ,hσ,hu⟩ := hl.calibrated_subseq hp hy tendsto_const_nhds hi hd
    (fun n => le_rfl)
  exact ⟨u,y,h,D ∘ σ,V ∘ σ,Y ∘ σ,ht'.comp hσ.tendsto_atTop,fun _ => ⟨hD _,ho _⟩,hu⟩

end HeatSelection
