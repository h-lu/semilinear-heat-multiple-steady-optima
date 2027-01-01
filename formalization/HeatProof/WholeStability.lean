module

public import HeatProof.WholeContraction

/-!
# Stability for the full-line graph with an exponentially weighted residual
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}

namespace Decay
variable (d : Decay D) {δ M K : ℝ}

variable {L : ℝ} {G : ℝ → E g → E g}


theorem absorb (hδ : 0 < δ) (hz : δ ≤ d.k)
    (hL : 0 ≤ L) (hs : d.coeff δ*L ≤ 1/2)
    (h : Arc D.ref univ X f) (hx : Growth δ X)
    (hp : ‖D.posCoord (X 0)‖ ≤ R) (hv : ‖D.velCoord (X 0)‖ ≤ R)
    (hf : ∀ t, ‖f t‖ ≤ L*‖X t‖ + R*Real.exp (δ*|t|)) :
    ExpBound δ (2*d.coeff δ*R) X := by
  obtain ⟨U,hu⟩ := hx.represent (continuousOn_univ.mp h.cont)
  have hU := expand_bound δ U
  rw [hu] at hU
  have ht : ExpBound δ (L*‖U‖+R) f := by
    intro t
    rw [add_mul,mul_assoc]
    exact (hf t).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hU t) hL) _)
  have hj := le_add_of_nonneg_left (a := R) (mul_nonneg hL (norm_nonneg U))
  have he := d.estimate hδ hz h hx ht (hp.trans hj) (hv.trans hj)
  rw [← hu] at he
  apply hU.mono
  linarith only [expand_le he,mul_le_mul_of_nonneg_right hs (norm_nonneg U)]

theorem compare (hδ : 0 < δ) (hz : δ ≤ d.k)
    (hL : 0 ≤ L) (hs : d.coeff δ*L ≤ 1/2)
    (h : Arc D.ref univ X f) (hx : Growth δ X)
    (j : Arc D.ref univ Y k) (hy : Growth δ Y)
    (hp : ‖D.posCoord (X 0-Y 0)‖ ≤ R) (hv : ‖D.velCoord (X 0-Y 0)‖ ≤ R)
    (hf : ∀ t, ‖f t-k t‖ ≤ L*‖X t-Y t‖ + R*Real.exp (δ*|t|)) :
    ExpBound δ (2*d.coeff δ*R) (X-Y) :=
  d.absorb hδ hz hL hs (h.sub j) (hx.sub hy) hp hv hf

theorem determined (hδ : 0 < δ) (hz : δ ≤ d.k)
    (hL : 0 ≤ L) (hs : d.coeff δ*L ≤ 1/2)
    (h : Arc D.ref univ X f) (hx : Growth δ X)
    (j : Arc D.ref univ Y k) (hy : Growth δ Y)
    (hp : D.posCoord (X 0) = D.posCoord (Y 0)) (hv : D.velCoord (X 0) = D.velCoord (Y 0))
    (hf : ∀ t, ‖f t-k t‖ ≤ L*‖X t-Y t‖) : X = Y := by
  have he := d.compare (R := 0) hδ hz hL hs h hx j hy
    (by simp [hp]) (by simp [hv]) (by intro t;simpa only [zero_mul,add_zero] using hf t)
  funext t
  simpa [sub_eq_zero] using he t

end Decay

theorem ExpBound.at_zero {δ : ℝ} (h : ExpBound δ R X) : ‖X 0‖ ≤ R := by simpa using h 0

theorem ExpBound.zero {δ : ℝ} : ExpBound δ 0 (0 : ℝ → E g) := by intro; simp

theorem Arc.translate (h : Arc V univ X f) (t : ℝ) :
    Arc V univ (fun r => X (t+r)) (fun r => f (t+r)) := h.shift t

end Spectral
end HeatSelection.Switch
