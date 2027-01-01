module

public import HeatProof.CubicCut

/-!
# Spatial derivatives of the localized periodic state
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
variable (hf : Gate R r f) (hu : HeatJets ε U) (hd : Scale ε (2*R+1))

def piece (f : ℝ → ℝ) (R : ℝ) (U : ℕ → ℝ → ℝ) (t x : ℝ) :=
  f x * series U t (R-x)

def pieceX (f : ℝ → ℝ) (R : ℝ) (U : ℕ → ℝ → ℝ) (t x : ℝ) :=
  piece (deriv f) R U t x - piece f R (shiftCoeff U) t x

def pieceXX (f : ℝ → ℝ) (R : ℝ) (U : ℕ → ℝ → ℝ) (t x : ℝ) :=
  pieceX (deriv f) R U t x - pieceX f R (shiftCoeff U) t x

theorem piece_cont (hR : 0 < R) (hf : Continuous f) (h : SeriesOn (2*R+1) U) :
    Joint R (piece f R U) :=
  (joint_space R hf).mul (piece_joint hR h)

theorem pieceX_cont (hR : 0 < R) (hf : ContDiff ℝ ∞ f)
    (h : SeriesOn (2*R+1) U) (hs : SeriesOn (2*R+1) (shiftCoeff U)) :
    Joint R (pieceX f R U) :=
  (piece_cont hR (hf.deriv' (n := ∞)).continuous h).sub (piece_cont hR hf.continuous hs)

theorem piece_space (hR : 0 < R) (hf : ContDiff ℝ ∞ f)
    (h : SeriesOn (2*R+1) U) (hs : SeriesOn (2*R+1) (shiftCoeff U))
    (hx : s ∈ Icc (-R) R) (t : ℝ) :
    HasDerivAt (piece f R U t) (pieceX f R U t s) s := by
  have h₁ := (hf.differentiable (by simp) s).hasDerivAt
  have h₂ := (h.space hs (room hR hx) t).comp s ((hasDerivAt_id' s).const_sub R)
  convert h₁.mul h₂ using 1
  · rfl
  simp only [pieceX,piece,Function.comp_apply]
  ring

include hf hu hd

omit hf in
theorem piece_time (hR : 0 < R) (hx : s ∈ Icc (-R) R) (t : ℝ) :
    HasDerivAt (fun τ => piece f R U τ s) (piece f R (timeCoeff U) t s) t :=
  (hu.time_deriv hd (room hR hx).le t).const_mul (f s)

theorem piece_space₂ (hR : 0 < R) (hx : s ∈ Icc (-R) R) (t : ℝ) :
    HasDerivAt (pieceX f R U t) (pieceXX f R U t s) s :=
  (piece_space hR (hf.smooth.deriv' (n := ∞)) (hu.main hd)
    (hu.first_space hd) hx t).sub (piece_space hR hf.smooth (hu.first_space hd)
    (hu.second_space hd) hx t)

theorem pieceXX_cont (hR : 0 < R) : Joint R (pieceXX f R U) :=
  (pieceX_cont hR (hf.smooth.deriv' (n := ∞)) (hu.main hd)
    (hu.first_space hd)).sub (pieceX_cont hR hf.smooth (hu.first_space hd)
    (hu.second_space hd))

end HeatSelection.Cubic
