module

public import HeatProof.CollarReading

/-!
# Combining both sides of a symmetric observation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {ι : Type} {d M C k : ℝ} {n m : ℕ} {a b c e : ι → ℝ}
    {u v w h f j p q z y : ι → ℝ → ℝ}
variable {R η θ T L H : ℝ} {κ : Kernels} {A B : Side → ι → ℝ}

def TwoSides (R d : ℝ) (u : ι → ℝ → ℝ) (A B : Side → ι → ℝ) (c : ι → ℝ) :=
  ∀ i, Collar d (fun j => face i R (u j)) (A i) (B i) c

theorem TwoSides.read (κ : Kernels) (T : ℝ) (hu : TwoSides R d u A B c)
    (hd : d ≤ R) (hc : ∀ i, ContinuousOn (u i) (Icc (-R) R)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : ι) ⦃θ M η : ℝ⦄, |θ| ≤ T → 0 < η → η ≤ 1 →
      2*η ≤ d → |M| *η ≤ 1 →
      |κ.reward R η θ M (u i) - θ*((B .right i+B .left i)/2)| ≤ K* |c i| *η := by
  have h (s : Side) := (hu s).readings κ T fun i =>
    (face_cont s (hc i)).mono (Icc_subset_Icc_right hd)
  obtain ⟨K,hK,h₁⟩ := h .right
  obtain ⟨L,hL,h₂⟩ := h .left
  refine ⟨(K+L)/2,by positivity,?_⟩
  intro i θ M η ht hη hη' h' hm
  rw [κ.readings,abs_le]
  have hr := abs_le.mp (h₁ i ht hη hη' h' hm)
  have hl := abs_le.mp (h₂ i ht hη hη' h' hm)
  constructor <;> linarith only [hr.1,hr.2,hl.1,hl.2]

end HeatSelection.Cubic
