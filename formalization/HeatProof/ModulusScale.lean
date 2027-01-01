module

public import HeatProof.ModulusBound

/-!
# Iterated bounds for frequency-weighted amplitudes and derivatives
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {ι : Type} {d M C k : ℝ} {n m : ℕ} {a b c e : ι → ℝ}
    {u v w h f j p q z y : ι → ℝ → ℝ}

variable {V S D J Q : ι → ℝ → ℝ} {ν : ι → ℝ}

theorem Size.restrict {d' : ℝ} (hu : Size d n u) (hd : d' ≤ d) : Size d' n u := by
  obtain ⟨C,hC,h⟩ := hu
  exact ⟨C,hC,fun i t ht => h i t (Icc_subset_Icc_right hd ht)⟩

def freq (ν : ι → ℝ) := fun i => (ν i)^2

theorem scale_system (he : ∀ i, ModulusSystem d (ν i) (Q i) (V i) (S i) (D i) (J i)) :
    ∀ i, ModulusSystem d (ν i) (Q i) (weight (freq ν) V i) (weight (freq ν) S i)
      (weight (freq ν) D i) (weight (freq ν) J i) := fun i => (he i).scale (sq_nonneg _)

theorem modulus_size (hd : 0 < d)
    (he : ∀ i, ModulusSystem (2*d) (ν i) (Q i) (V i) (S i) (D i) (J i))
    (hv : Size (2*d) 0 V) :
    Size d 0 D ∧ Size d 0 (weight (freq ν) V) := by
  obtain ⟨C,hC,h⟩ := hv
  have h₁ (i) (t) (ht : t ∈ Icc 0 d) := (he i).smaller hd
    (M := C) (fun r hr => (le_abs_self _).trans (by simpa using h i r hr)) ht
  have hs : Icc 0 d ⊆ Icc 0 (2*d) := Icc_subset_Icc_right (show d ≤ 2*d by linarith)
  constructor
  · refine Size.of_bound (M := C/(d/4)^2) (by positivity) ?_
    intro i t ht
    rw [abs_of_nonneg ((he i).sq t (hs ht))]
    exact (h₁ i t ht).1
  refine Size.of_bound (M := C/(d/4)^4) (by positivity) ?_
  intro i t ht
  rw [weight,freq,abs_of_nonneg (mul_nonneg (sq_nonneg _) ((he i).norm t (hs ht)))]
  exact (h₁ i t ht).2

theorem modulus_iterate (hd : 0 < d)
    (he : ∀ i, ModulusSystem (2*(2*(2*d))) (ν i) (Q i) (V i) (S i) (D i) (J i))
    (hv : Size (2*(2*(2*d))) 0 V) :
    Size d 0 V ∧ Size d 0 D ∧ Size d 0 (weight (freq ν) V) ∧
    Size d 0 (weight (freq ν) D) ∧ Size d 0 (weight (freq ν) (weight (freq ν) V)) ∧
    Size d 0 (weight (freq ν) (weight (freq ν) D)) := by
  have step {s : ℝ} (hs : 0 < s) : s ≤ 2*s := by linarith
  have h₁ := step hd
  have h₂ := step (mul_pos two_pos hd)
  have h₃ := step (mul_pos two_pos (mul_pos two_pos hd))
  obtain ⟨hD,hv'⟩ := modulus_size (by positivity) he hv
  have he' := scale_system (fun i => (he i).restrict h₃)
  obtain ⟨hD',hv''⟩ := modulus_size (by positivity) he' hv'
  have he'' := scale_system (fun i => (he' i).restrict h₂)
  exact ⟨hv.restrict ((h₁.trans h₂).trans h₃),hD.restrict (h₁.trans h₂),
    hv'.restrict (h₁.trans h₂),hD'.restrict h₁,hv''.restrict h₁,(modulus_size hd he'' hv'').1⟩

end HeatSelection.Cubic
