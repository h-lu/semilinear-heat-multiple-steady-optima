module

public import HeatProof.WellFrames

/-!
# Uniform smallness of the state and shifted adjoint at both wells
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


theorem Well.r_ae (w : D.Well) :
    ∀ᵐ ξ ∂dx g, w.r ξ = w.d * w.R ξ := by
  have hh := Lp.coeFn_smul w.d w.R
  conv at hh => lhs; rw [w.unscale_r]
  exact hh

namespace AxisLimit
variable (h : AxisLimit w u)
include h

theorem left : Uniform g (fun n => (w n).A) (fun ξ => -D.Y ξ) := by
  have hb : BoundedBy (-D.Y) (size g) := by
    filter_upwards [D.Y_bounded,Lp.coeFn_neg D.Y] with ξ hh he using by rwa [he,Pi.neg_apply,abs_neg]
  exact (Uniform.field h.a (size_pos D.hg).le hb).congr (fun _ => EventuallyEq.rfl)
    (Lp.coeFn_neg D.Y).symm

theorem right : Uniform g (fun n => (w n).R) (fun ξ => -D.P ξ) := by
  have hb : BoundedBy (-D.P) D.ceiling := by
    filter_upwards [D.P_sup,Lp.coeFn_neg D.P] with ξ hh he using by rwa [he,Pi.neg_apply,abs_neg]
  exact (Uniform.field h.r D.ceiling_pos.le hb).congr (fun _ => EventuallyEq.rfl)
    (Lp.coeFn_neg D.P).symm

theorem site_zero (i : Bool) : Uniform g (fun n => (w n).site i) 0 := by
  cases i
  · apply (Uniform.constants (c := 0) g (a := fun _ => 0) tendsto_const_nhds).congr
    · exact fun _ => Lp.coeFn_zero _ _ _
    exact EventuallyEq.rfl
  apply ((Uniform.constants g h.scale).mul h.left).congr
  · exact fun n => (w n).a_ae
  exact Eventually.of_forall fun ξ => (zero_mul _).symm

theorem price (i : Bool) : Uniform g (fun n => (w n).shifted i) 0 := by
  cases i
  · apply (Uniform.constants (c := 0) g (a := fun _ => 0) tendsto_const_nhds).congr
    · exact fun _ => Lp.coeFn_zero _ _ _
    exact EventuallyEq.rfl
  apply ((Uniform.constants g h.scale).mul h.right).congr
  · exact fun n => (w n).r_ae
  exact Eventually.of_forall fun ξ => (zero_mul _).symm

theorem slope_zero_limit (i : Bool) :
    Uniform g (fun n ξ => Switch.slope ((w n).site i ξ)) 0 := by
  simpa only [slope_zero,Pi.zero_def] using (h.site_zero i).at_zero slope_lip.continuous.continuousAt

theorem bend (i : Bool) :
    Uniform g (fun n ξ => Switch.bend ((w n).site i ξ)) (fun _ => 1) := by
  have hb : Continuous Switch.bend :=
    continuous_const.div (root_diff.continuous.pow 3) (fun x => pow_ne_zero _ (root_pos x).ne')
  simpa only [bend_zero] using (h.site_zero i).at_zero hb.continuousAt

end AxisLimit
end Datum
end HeatSelection.Switch
