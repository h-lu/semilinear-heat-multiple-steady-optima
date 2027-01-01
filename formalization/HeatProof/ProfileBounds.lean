module

public import HeatProof.IntervalSteady

/-!
# A uniform wall bound retaining the small-input scale
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {n m : ℕ} {ψ φ : ℝ → ℝ}
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}
variable {A B Z H₁ H₂ J : H (segment r R)} {F G I : U (segment r R)}
    {P : Problem (segment r R)} {hp : Model P}
    {D : Linearized (κ.problem R r β θ M η) A B}
variable {x Q : ℝ → ℝ}
variable {ρ e σ' τ : ℕ → ℝ} {σ ι : ℕ → ℕ} {U₁ U₂ V₁ V₂ : ℕ → ℝ → ℝ}
variable {i : Side} {d₁ d₂ : Side → ℝ → ℝ} {g₁ g₂ : ℕ → ℝ → ℝ}

def level (F : U (segment r R)) := min (amount F) 1

theorem level_nonneg (F : U (segment r R)) : 0 ≤ level F :=
  le_min (amount_nonneg _) zero_le_one

theorem level_le (F : U (segment r R)) : level F ≤ 1 := min_le_right _ _

theorem level_coeff {α : Type} {ρ : α → ℝ} (G₁ : ∀ n, U (segment (ρ n) R)) :
    Coeff (fun n => level (G₁ n)) :=
  ⟨1,zero_le_one,fun n => (abs_of_nonneg (level_nonneg (G₁ n))).le.trans (level_le _)⟩

theorem cube_coeff {α : Type} {ρ : α → ℝ} (G₁ : ∀ n, U (segment (ρ n) R)) :
    Coeff (fun n => level (G₁ n)^3) :=
  ⟨1,zero_le_one,fun n => by
    rw [abs_of_nonneg (pow_nonneg (level_nonneg (G₁ n)) _)]
    exact pow_le_one₀ (level_nonneg _) (level_le _)⟩

def envelope (R : ℝ) := 2*R+8/R

theorem envelope_pos (hR : 0 < R) : 0 < envelope R := by unfold envelope;positivity

theorem Profile.on_face (ha : Profile A F u v) (h : r ≤ R/2) (i : Side)
    (ht : t ∈ Icc 0 (width R)) : |face i R u t| ≤ envelope R*level F := by
  have hR := ha.positive
  have hlo := ha.control.sup _ (i.mem (Icc_subset_Icc_right (width_le hR) ht))
  have hw : R/4 ≤ R-r-t := by linarith only [ht.2,width_small R,h,hR]
  have ht' : t ∈ Icc 0 (R-r) := ⟨ht.1,by linarith⟩
  have hhi := (ha.arc i le_rfl).wall_bound ht'
  unfold level envelope
  rcases le_total (amount F) 1 with he|he
  · rw [min_eq_left he]
    exact hlo.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (amount_nonneg F))
  rw [min_eq_right he,mul_one]
  apply le_trans _ (le_add_of_nonneg_left (by positivity : 0 ≤ 2*R))
  rw [le_div_iff₀ hR]
  linarith only [hhi,mul_le_mul_of_nonneg_right hw (abs_nonneg (face i R u t))]

theorem Profile.width_arc (ha : Profile A F u v) (h : r ≤ R/2) (i : Side) :
    Arc (width R) (face i R u) (inward i R v) :=
  ha.arc i (by linarith only [h,ha.positive,width_small R])

theorem Profile.wall (ha : Profile A F u v) (h : r ≤ R/2) (i : Side) :
    |inward i R v 0| ≤ envelope R/width R *level F := by
  have hd := width_pos ha.positive
  have ht := right_mem_Icc.mpr hd.le
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  exact ((ha.width_arc h i).abs_lower ht).trans (ha.on_face h i ht)

end HeatSelection.Cubic
