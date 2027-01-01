module

public import HeatProof.CubicPiece

/-!
# Even reflection and the equation outside the actuator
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

def reflectSum (Y : ℝ → ℝ → ℝ) (t x : ℝ) := Y t x+Y t (-x)

theorem reflect_even (Y : ℝ → ℝ → ℝ) (t x : ℝ) :
    reflectSum Y t (-x) = reflectSum Y t x := by simp [reflectSum,add_comm]

theorem Joint.reflect (h : Joint R Y₀) : Joint R (reflectSum Y₀) := h.add h.neg_x

include hf in
theorem reflect_piece (hr : 0 < r) (hx : s ∈ Icc r R) (U : ℕ → ℝ → ℝ) (t : ℝ) :
    reflectSum (piece f R U) t s = series U t (R-s) := by
  have h₁ := hf.on_data hx
  have h₂ := hf.off_data (neg_nonpos.mpr (hr.le.trans hx.1))
  simp only [reflectSum,piece,h₁.1,h₂.1,zero_mul,one_mul,add_zero]

include hf in
theorem reflect_pieceXX (hr : 0 < r) (hx : s ∈ Icc r R) (U : ℕ → ℝ → ℝ) (t : ℝ) :
    reflectSum (pieceXX f R U) t s = series (shiftCoeff (shiftCoeff U)) t (R-s) := by
  have h₁ := hf.on_data hx
  have h₂ := hf.off_data (neg_nonpos.mpr (hr.le.trans hx.1))
  simp [reflectSum,pieceXX,pieceX,piece,h₁.1,h₁.2.1,h₁.2.2,h₂.1,h₂.2.1,h₂.2.2]

include hf hu hd

theorem reflect_outside (hr : 0 < r) (t : ℝ) (hx : s ∈ Icc (-R) R) (hs : r ≤ |s|) :
    reflectSum (piece f R (timeCoeff U)) t s-reflectSum (pieceXX f R U) t s+
      reflectSum (piece f R U) t s^3 = 0 := by
  have hR := hr.trans_le (hs.trans (abs_le.mpr hx))
  have h (x) (hi : x ∈ Icc r R) :
      reflectSum (piece f R (timeCoeff U)) t x-reflectSum (pieceXX f R U) t x+
        reflectSum (piece f R U) t x^3 = 0 := by
    rw [reflect_piece hf hr hi,reflect_pieceXX hf hr hi,reflect_piece hf hr hi,
      hu.pde hd (room hR ⟨by linarith [hi.1],hi.2⟩).le]
    ring
  have he := h |s| ⟨hs,abs_le.mpr hx⟩
  rcases le_total 0 s with hp|hp
  · rwa [abs_of_nonneg hp] at he
  rwa [abs_of_nonpos hp,reflect_even,reflect_even,reflect_even] at he

theorem reflect_space (hg : Allowed (segment r R)) (t : ℝ) :
    ∃ v, Ends R (reflectSum (piece f R U) t) v (reflectSum (pieceXX f R U) t) := by
  have hR : 0 < R := hg.outer_pos
  have hr : 0 < r := hg.2.2.1
  have ht := neg_le_self hR.le
  have h₀ : reflectSum (piece f R U) t R = 0 := by
    rw [reflect_piece hf hr (right_mem_Icc.mpr (show r < R from hg.2.2.2).le),sub_self,hu.wall hd]
  have h₁ := (piece_cont hR hf.smooth.continuous (hu.main hd)).reflect
  have h₂ := pieceX_cont hR hf.smooth (hu.main hd) (hu.first_space hd)
  have h₃ := (pieceXX_cont hf hu hd hR).reflect
  have hc := h₂.sub h₂.neg_x
  refine ⟨_,⟨Primitive.of_deriv ht (h₁.spatial t) (hc.spatial t) ?_,
    Primitive.of_deriv ht (hc.spatial t) (h₃.spatial t) ?_⟩,(reflect_even _ _ _).trans h₀,h₀⟩
  · intro x hx
    have hh {s} (h : s ∈ Icc (-R) R) := piece_space hR hf.smooth (hu.main hd) (hu.first_space hd) h t
    have hi := hh (Ioo_subset_Icc_self hx)
    have hj := (hh (s := -x) ⟨by linarith [hx.2],by linarith [hx.1]⟩).comp x
      (hasDerivAt_id' x).neg
    convert hi.add hj using 1 <;> first | rfl | simp [sub_eq_add_neg]
  intro x hx
  have hi := piece_space₂ hf hu hd hR (Ioo_subset_Icc_self hx) t
  have hj := (piece_space₂ hf hu hd hR (s := -x) ⟨by linarith [hx.2],by linarith [hx.1]⟩ t).comp x
    (hasDerivAt_id' x).neg
  convert hi.sub hj using 1 <;> first | rfl | simp [reflectSum]

end HeatSelection.Cubic
