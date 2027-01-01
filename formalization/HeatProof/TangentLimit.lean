module

public import HeatProof.SteadyTie

/-!
# First variation and its measured limit along shrinking actuators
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

theorem FieldLimit.size (hu : FieldLimit (-R) R U₁ u) (i : Side) (hd : d ≤ R) :
    Size d 0 (fun n => face i R (U₁ n)) := by
  obtain ⟨C,hC,h⟩ := (hu.face_limit i).bound
  exact Size.of_bound hC fun n t ht => h n t (Icc_subset_Icc_right hd ht)

theorem tangent_read (κ : Kernels) (hs : Shrinking R ρ μ εₙ)
    (hp : ∀ n, Profile (X₁ n) (G₁ n) (U₁ n) (V₁ n))
    (he : ∀ n, Line (G₂ n) (U₂ n) (V₂ n) (fun t => 3*(U₁ n t)^2*U₂ n t))
    (hu : FieldLimit (-R) R U₁ u) (hx : FieldLimit (-R) R U₂ x)
    (hv : TraceLimit R V₁ b) (hw : TraceLimit R V₂ c)
    (ht : Tendsto Θ atTop (𝓝 θ)) :
    Tendsto (fun n => κ.reward R (εₙ n) (Θ n) (μ n) (U₂ n)) atTop (𝓝 (θ*(3*b^2*c))) := by
  have hR := (hs.valid 0).outer
  have hd := width_pos hR
  have hd' := width_one R
  have H : TwoSides R (width R) U₂ (fun i n => inward i R (V₂ n) 0)
      (fun i n => 3*inward i R (V₁ n) 0^2 * inward i R (V₂ n) 0) (fun _ => 1) := by
    intro i
    obtain ⟨_,hq⟩ := potential_second hd hd' (hu.size i (width_le hR))
      (fun n => (hp n).width_arc (hs.valid n).small i)
    exact (homogeneous_collar hd hd' (hx.size i (width_le hR)) hq
      (v := fun n => inward i R (V₂ n))
      (fun n => (he n).exterior i (hs.valid n).collar) (fun n => (he n).face_start i)).2
  exact H.limit κ hs hx.regular (Coeff.const 1) ht
    (fun i => (((hv i).pow 2).const_mul 3).mul (hw i))

theorem tangent_subseq (hs : Shrinking R ρ μ εₙ)
    (he : ∀ n, Line (G₂ n) (U₂ n) (V₂ n) (fun t => 3*(U₁ n t)^2*U₂ n t))
    (hu : FieldLimit (-R) R U₁ u) (h : Reflected R u)
    (hb : ∀ n, amount (G₂ n) ≤ C)
    (hm : Tendsto (fun n => mass (G₂ n)) atTop (𝓝 a)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x p, FieldLimit (-R) R (U₂ ∘ σ) x ∧
      PointData R a x (fun t => 3*u t^2*x t) p ∧ TraceLimit R (V₂ ∘ σ) (p 0) := by
  have hR := (hs.valid 0).outer
  have hc n : ControlBound R C (U₂ n) := by
    refine ((he n).bounded (amount_nonneg (G₂ n))
      ((he n).gradient ?_)).mono hR (amount_nonneg _) (hb n)
    intro t _
    exact (mul_nonneg (show 0 ≤ 3*(U₁ n t)^2 by positivity)
      (sq_nonneg (U₂ n t))).trans_eq (by ring)
  obtain ⟨x,σ,hσ,hx⟩ := field_subseq hR hc
  have hf := ((FieldLimit.const (-R) R 3).mul ((hu.subseq hσ).pow 2)).mul hx
  obtain ⟨D,hD,hV⟩ := point_load (hs.subseq hσ).radius
    (fun n => he (σ n)) hx hf (hm.comp hσ.tendsto_atTop)
  exact ⟨σ,hσ,x,_,hx,hD.tangent hV hR h⟩

end HeatSelection.Cubic
