module

public import HeatProof.SecantTrial

/-!
# Second-order fields along sequences of possible obstructions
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
variable {G₁ G₂ : ∀ n, U (segment (ρ n) R)} {QQ : ℕ → ℝ → ℝ}
variable {T : ℝ} {εₙ μ Θ : ℕ → ℝ} {A₁ A₂ : Side → ℕ → ℝ} {θ₀ : ℝ}
variable {X₁ X₂ : ∀ n, H (segment (ρ n) R)}
variable {Y₁ Y₂ W₁ W₂ J₁ P₁ : ℕ → ℝ → ℝ} {mode : Bool}
    {D₁ : ∀ n, Trial κ β (Θ n) (μ n) (εₙ n) (X₁ n) (U₁ n) (U₂ n)}

theorem FieldLimit.secant (ha : FieldLimit (-R) R U₁ u) (hw : FieldLimit (-R) R U₂ u) :
    FieldLimit (-R) R (fun n => secQ (U₁ n) (U₂ n)) (fun t => 3*u t^2) := by
  rw [← secQ_same]
  exact ((hw.pow 2).add (hw.mul ha)).add (ha.pow 2)

theorem FieldLimit.load (ha : FieldLimit (-R) R U₁ u) (hw : FieldLimit (-R) R U₂ u)
    (hx : FieldLimit (-R) R Y₁ x) (hy : FieldLimit (-R) R Y₂ y) :
    FieldLimit (-R) R (fun n => secondLoad (U₁ n) (U₂ n) (Y₁ n) (Y₂ n))
      (fun t => 6*u t*(x t^2+y t^2)) := by
  rw [← secondLoad_same]
  have h := FieldLimit.const (-R) R 2
  exact (h.mul ((h.mul ha).add hw)).mul ((hx.pow 2).add (hy.pow 2))

theorem mass_zero (r R : ℝ) : mass (0 : U (segment r R)) = 0 := by
  apply integral_eq_zero_of_ae
  exact (axis_ae_input (r := r) (R := R) (P := fun ξ => (0 : U (segment r R)) ξ = 0)).mp
    (Lp.coeFn_zero ℝ 2 (du (segment r R)))

theorem second_subseq (hs : Shrinking R ρ μ εₙ)
    (he : ∀ n, Line (0 : U (segment (ρ n) R)) (J₁ n) (P₁ n)
      (fun t => 3*U₁ n t^2*J₁ n t+Y₁ n t))
    (hu : FieldLimit (-R) R U₁ u) (hf : FieldLimit (-R) R Y₁ f)
    (hsu : Reflected R u) (hsf : Reflected R f) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ j h, FieldLimit (-R) R (J₁ ∘ σ) j ∧
      PointData R 0 j (fun t => 3*u t^2*j t+f t) h ∧ TraceLimit R (P₁ ∘ σ) (h 0) := by
  have hR := (hs.valid 0).outer
  obtain ⟨C,hC,h⟩ := hf.bound
  have hc (n) : ControlBound R (2*R*C) (J₁ n) := by
    refine (he n).bounded (by positivity) ((he n).source_grad hC ?_)
    intro t ht
    have hh : -(J₁ n t*Y₁ n t) ≤ |J₁ n t| *C := (neg_le_abs (J₁ n t*Y₁ n t)).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h n t ht) (abs_nonneg _))
    linarith only [hh,show 0 ≤ U₁ n t^2*J₁ n t^2 by positivity]
  obtain ⟨j,σ,hσ,hj⟩ := field_subseq hR hc
  have ha := (((FieldLimit.const (-R) R 3).mul ((hu.subseq hσ).pow 2)).mul hj).add (hf.subseq hσ)
  obtain ⟨D,hD,hV⟩ := point_load (hs.subseq hσ).radius (fun n => he (σ n)) hj ha
    (tendsto_const_nhds.congr fun n => (mass_zero (ρ (σ n)) R).symm)
  exact ⟨σ,hσ,j,_,hj,hD.linear hV hR hsu hsf⟩

end HeatSelection.Cubic
