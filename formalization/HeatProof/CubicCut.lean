module

public import HeatProof.CubicMotion

/-!
# A smooth cutoff agreeing with the right exterior and vanishing on the opposite half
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

structure Gate (R r : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  on : ∀ t ∈ Icc r R, f =ᶠ[𝓝 t] 1
  off : ∀ t ≤ 0, f =ᶠ[𝓝 t] 0

theorem gate_exists (hg : Allowed (segment r R)) : ∃ f, Gate R r f := by
  have hr : 0 < r := hg.2.2.1
  have hR : r < R := hg.2.2.2
  let φ : ContDiffBump R := ⟨R-r/2,R-r/4,by linarith,by linarith⟩
  refine ⟨φ,φ.contDiff,?_,?_⟩
  · intro t ht
    apply φ.eventuallyEq_one_of_mem_ball
    rw [Metric.mem_ball,Real.dist_eq]
    change |t-R| < R-r/2
    exact abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  intro t ht
  filter_upwards [gt_mem_nhds (show t < r/4 by linarith)] with s hs
  apply φ.zero_of_le_dist
  rw [Real.dist_eq]
  change R-r/4 ≤ |s-R|
  linarith only [hs,neg_le_abs (s-R)]

theorem Gate.on_data (h : Gate R r f) (ht : t ∈ Icc r R) :
    f t = 1 ∧ deriv f t = 0 ∧ deriv (deriv f) t = 0 := by
  have he := h.on t ht
  refine ⟨he.eq_of_nhds,?_,?_⟩
  · rw [he.deriv_eq]
    simp
  rw [he.deriv.deriv_eq]
  simp

theorem Gate.off_data (h : Gate R r f) (ht : t ≤ 0) :
    f t = 0 ∧ deriv f t = 0 ∧ deriv (deriv f) t = 0 := by
  have he := h.off t ht
  refine ⟨he.eq_of_nhds,?_,?_⟩
  · rw [he.deriv_eq]
    simp
  rw [he.deriv.deriv_eq]
  simp

theorem room (hR : 0 < R) (hx : s ∈ Icc (-R) R) : |R-s| < 2*R+1 :=
  abs_lt.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem piece_joint (hR : 0 < R) (hu : SeriesOn (2*R+1) U) :
    Joint R (fun t x => series U t (R-x)) :=
  hu.continuous.comp (f := fun p : ℝ × ℝ => (p.1,R-p.2)) (by fun_prop)
    (fun _ hx => (room hR hx).le)

end HeatSelection.Cubic
