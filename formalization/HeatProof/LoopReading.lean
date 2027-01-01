module

public import HeatProof.WallRemainder

/-!
# Smooth probe errors for the true periodic motion
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {T D A E N : ℝ} {n m i k : ℕ} {U V : ℕ → ℝ → ℝ}
variable {κ : Kernels} {β : ℝ} {X Y : H (segment r R)}
    {Y₀ V₀ L₀ D₀ F₀ : ℝ → ℝ → ℝ}
variable {Y' : ℝ → ℝ → ℝ} {y' : Path (segment r R)} {u' : Input (segment r R)}

theorem PeriodicExample.measure (h : PeriodicExample R r ε U Y' y' u')
    {ψ : ℝ → ℝ} (hψ : Extracts n ψ) (hn : n = 5 ∨ n = 11) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃η M : ℝ⦄, Regime R r M η → ∀ t,
      |both ψ n R η (Y' t) - (if n = 5 then U 5 t else U 11 t)| ≤ C*η^2 := by
  obtain ⟨C,hC,ht⟩ := h.tail
  obtain ⟨K,hK,hψ'⟩ := hψ.estimate_poly hn
  refine ⟨K*C,by positivity,?_⟩
  intro η M hr t
  have hd : 2*η ≤ min 1 (R-r) := le_min (hr.fit.trans (width_one _)) hr.inside.le
  have hle : min 1 (R-r) ≤ R := (min_le_right _ _).trans (sub_le_self _ hr.radius.le)
  have he (i : Side) := hψ' hr.layer hr.narrow hd hC
    ((face_cont i (h.joint.spatial t)).mono (Icc_subset_Icc_right hle)) (ht i t)
  have h₁ := abs_le.mp (he .right)
  have h₂ := abs_le.mp (he .left)
  rw [both,abs_le,show plus R (Y' t) = face .right R (Y' t) from rfl,
    show minus R (Y' t) = face .left R (Y' t) from rfl]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem PeriodicExample.reward (h : PeriodicExample R r ε U Y' y' u')
    (κ : Kernels) (hT : 1 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃η M θ : ℝ⦄, Regime R r M η → θ ∈ Icc 0 T → ∀ t,
      M*(103950*U 11 t)-C ≤ κ.reward R η θ M (Y' t) := by
  obtain ⟨K,hK,h₁⟩ := h.measure κ.low_spec (.inl rfl)
  obtain ⟨L,hL,h₂⟩ := h.measure κ.high_spec (.inr rfl)
  have ha := amp_nonneg h.scale.pos 5
  have ht := zero_le_one.trans hT
  refine ⟨T*20*(K+amp ε 5)+103950*L,by positivity,?_⟩
  intro η M θ hr hθ t
  have hh := h₁ hr t
  have hj := h₂ hr t
  norm_num at hh hj
  have hb := h.jets.amp_bound 5 t
  have he : |both κ.fifth 5 R η (Y' t)| ≤ K+amp ε 5 := by
    have hn := mul_le_of_le_one_right hK (pow_le_one₀ (n := 2) hr.layer.le hr.narrow)
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,
      (abs_le.mp hb).1,(abs_le.mp hb).2,hn]
  have hm := mul_le_mul (show |θ| ≤ T by rw [abs_of_nonneg hθ.1];exact hθ.2)
    he (abs_nonneg _) ht
  rw [← abs_mul] at hm
  have hM := mul_le_mul_of_nonneg_left hj (abs_nonneg M)
  rw [← abs_mul] at hM
  have h₃ : |M| *(L*η^2) ≤ L := by
    rw [show |M| *(L*η^2) = L*(|M| *η*η) by ring]
    exact mul_le_of_le_one_right hL
      ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hr.layer.le) hr.narrow).trans hr.gain)
  unfold Kernels.reward Kernels.low Kernels.eleventh
  linarith only [(abs_le.mp hm).1,(abs_le.mp hM).1,h₃]

end HeatSelection.Cubic
