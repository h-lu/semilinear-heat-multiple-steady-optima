module

public import HeatProof.ModulusIntegration

/-!
# Cancellation of orders below the eleventh observation at second variation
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

theorem modulus_start (hd' : d ≤ 1)
    (he : ∀ i, ModulusSystem d (ν i) (Q i) (V i) (S i) (D i) (J i))
    (hq : Size d 2 Q) (hv : Size d 0 V) (hD : Size d 0 D) :
    Size d 1 S ∧ Size d 2 V := by
  have hs : Size d 1 S := (hD.add ((hq.mul hv).mono hd' (by decide))).integrate
    (fun i => (he i).slope) (fun i => (he i).flat)
  exact ⟨hs,(hs.scale 2).integrate (fun i => (he i).amp) (fun i => (he i).zero)⟩

theorem modulus_first (hd : 0 ≤ d) (hd' : d ≤ 1)
    (he : ∀ i, ModulusSystem d (ν i) (Q i) (V i) (S i) (D i) (J i))
    (hq : Size d 2 Q) (hv : Size d 0 V) (hD : Size d 0 D)
    (hv' : Size d 0 (weight (freq ν) V)) (hD' : Size d 0 (weight (freq ν) D)) :
    First d 1 S (anti (fun i => D i 0) 0) ∧ First d 2 V (fun i => D i 0) := by
  obtain ⟨h₁,h₂⟩ := modulus_start hd' he hq hv hD
  have h₃ := (modulus_start hd' (scale_system he) hq hv' hD').2
  have h₄ : Size d 3 J := h₃.integrate (fun i => (he i).area) (fun i => (he i).start)
  have h₅ := (((hq.mul h₁).add h₄).scale 2).leading hd hD (fun i => (he i).speed)
  have hs := (h₅.plus_four (hq.mul h₂)).primitive (u := S) hd
    (fun i => (he i).slope) (fun i => (he i).flat)
  have hh := (hs.times (Coeff.const 2)).primitive (u := V) hd
    (fun i => (he i).amp) (fun i => (he i).zero)
  refine ⟨hs,?_⟩
  rw [show anti ((fun _ => (2:ℝ)) * anti (fun i => D i 0) 0) (0+1) =
    (fun i => D i 0) by ext; simp [anti];ring] at hh
  exact hh

theorem modulus_second (hd : 0 < d) (hd' : d ≤ 1)
    (he : ∀ i, ModulusSystem (2*(2*(2*d))) (ν i) (Q i) (V i) (S i) (D i) (J i))
    (hq : First d 2 Q a) (hv : Size (2*(2*(2*d))) 0 V) :
    ∃ b, Second d 2 V (fun i => D i 0) b := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := modulus_iterate hd he hv
  have he' i := (he i).restrict (show d ≤ 2*(2*(2*d)) by linarith only [hd])
  obtain ⟨hs,hV⟩ := modulus_first hd.le hd' he' (hq.size hd') h₁ h₂ h₃ h₄
  have hW := (modulus_first hd.le hd' (scale_system he') (hq.size hd') h₃ h₄ h₅ h₆).2
  have hj := hW.primitive (u := J) hd.le (fun i => (he' i).area) (fun i => (he' i).start)
  have hD := (((hq.mul hs hd').add hj).times (Coeff.const 2)).leading hd.le hd' h₂
    (fun i => (he' i).speed)
  have hS := (hD.plus_four (hq.mul hV hd')).primitive (u := S) hd.le
    (fun i => (he' i).slope) (fun i => (he' i).flat)
  have hh := (hS.times (Coeff.const 2)).primitive (u := V) hd.le
    (fun i => (he' i).amp) (fun i => (he' i).zero)
  exact ⟨_,hh.congr_coeff (fun i => by simp [anti];ring)⟩

end HeatSelection.Cubic
