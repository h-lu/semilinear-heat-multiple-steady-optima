module

public import HeatProof.LeadingResidual

/-!
# Strong convergence of the normalized residuals at both optima
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable {D : Datum g} {w : ℕ → D.Well} {σ : ℕ → ℕ} {d : ℝ} {u : U g}


theorem square_bound (D : Datum g) : BoundedBy D.Y₂ (size g^2) := by
  filter_upwards [D.Y₂_ae,D.Y_bounded] with ξ he hh
  rw [he,abs_of_nonneg (by positivity)]
  nlinarith only [sq_nonneg (D.Y ξ),sq_le_sq.mpr (hh.trans (le_abs_self _))]

namespace AxisLimit
variable (h : AxisLimit w u)
include h

theorem invScale : Tendsto (fun n => (w n).inverseScale) atTop (𝓝 D.τ) := by
  simpa only [Well.inverseScale,τ,inv_div] using h.amplitude.inv₀ D.amplitude_pos.ne'

theorem shrink_limit : Uniform g (fun n ξ => shrink ((w n).a ξ)) (fun _ => 1) := by
  have he : shrink 0 = 1 := by simp [shrink,root]
  simpa only [he,Well.site,↓reduceIte] using
    (h.site_zero true).at_zero shrink_cont.continuousAt

theorem residual_limit (i : Bool) : Tendsto (fun n => (w n).scaledRhs i)
    atTop (𝓝 (D.residualLimit i)) := by
  have hs := Uniform.field h.second (sq_nonneg _) D.square_bound
  have hj := Uniform.field h.core (sq_nonneg _) D.square_bound
  have he := Uniform.constants g h.invScale
  have ht := (Uniform.constants g h.small.level).mul D.fixed_N
  rw [nhds_prod_eq,Filter.tendsto_prod_iff']
  cases i
  · constructor
    · apply Uniform.strong
      exact (he.mul hs).congr (fun n => (w n).raw_zero.mono fun _ e => e.1)
        (D.leading_zero.mono fun _ e => e.1)
    apply Uniform.strong
    apply ((((ht.mul h.left).mul hj).neg).sub
      (((he.mul h.left).mul h.shrink_limit).mul h.right)).congr
    · exact fun n => (w n).raw_zero.mono fun _ e => e.2
    filter_upwards [D.leading_zero] with ξ e
    rw [e.2]; ring
  constructor
  · apply Uniform.strong
    exact (he.mul hj).neg.congr (fun n => (w n).raw_a.mono fun _ e => e.1)
      (D.leading_a.mono fun _ e => e.1)
  apply Uniform.strong
  apply (((ht.mul ((h.left.mul h.left).mul h.left)).mul (h.bend true)).add
    (((he.mul (h.bend true)).mul h.right).mul h.left)).congr
  · intro n
    filter_upwards [(w n).raw_a] with ξ e
    rw [e.2]
    simp only [Well.site,↓reduceIte];ring
  filter_upwards [D.leading_a] with ξ e
  rw [e.2];ring

end AxisLimit
end Datum
end HeatSelection.Switch
