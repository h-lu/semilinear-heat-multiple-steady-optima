module

public import HeatProof.ShotAbsorption

/-!
The nonlinear adjoint correction is bounded independently of both small parameters
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum.Well
variable {D : Datum g} (w : D.Well) {T R s t : ℝ} {x : H g} {y p : Path g} {u : Input g}

open Bounds
variable {K M A B : ℝ} {X : ℝ → E g}
namespace Shot
variable {w} (h : w.Shot K T X)
include h


theorem scaled (hw : w.Slim) (ht : t ∈ Icc 0 T) :
    PairBound (X t) (3*(K+ceilingN D)/w.ε) := by
  apply (h.sup hw t ht).mono
  rw [le_div_iff₀ w.ep, mul_assoc,add_mul,div_mul_cancel₀ _ w.ep.ne']
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_of_le_one_right h.nn w.range.small) _) (by norm_num)

theorem source (hw : w.Slim) (ht : t ∈ Icc 0 T) :
    BoundedBy (w.params.load (X t)) (7*(K+ceilingN D)) := by
  apply (w.load_bound hw (h.scaled hw ht)).mono
  rw [mul_assoc, mul_div_cancel₀ _ w.ep.ne']
  linarith only [h.nn]

theorem remainder (hw : w.Slim) {v : Path g} (hv : Response T w.terminal 0 v)
    (ht : t ∈ Icc 0 T) :
    BoundedBy ((X t).2-v (T-t)) (7*(K+ceilingN D)) := by
  have hp := ceilingN_pos D
  have hj := h.nn
  have hh := (h.backward ht).sub (hv.restrict (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1))
  rw [sub_self,sub_zero] at hh
  have h₁ : BoundedBy (0 : H g) (7*(K+ceilingN D)) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ he
    rw [he,Pi.zero_apply,abs_zero]
    positivity
  have he := hh.bound D.hg (by positivity) h₁ (by
    intro r hr
    exact h.source hw (t := T-r) ⟨by linarith only [ht.1,hr.2],sub_le_self _ hr.1⟩)
  simpa only [Pi.sub_apply,backwards,lastPart,sub_sub_cancel] using he

theorem adjoint_norm (hw : w.Slim) (p : Mode g) (ht : t ∈ Icc 0 T) :
    ‖(X t).2‖ ≤ 7*(K+ceilingN D)*‖ones g‖ +
      Real.exp (p.rate*(p.lag w-(T-t)))*(D.threshold*‖bump D.test‖) := by
  obtain ⟨v,hv⟩ := homogeneous D.hg h.time w.terminal
  have hh := p.trace_bound (w := w)
    (hv.restrict (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1))
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.remainder hw hv ht).norm_le hh)

end Shot

end Datum.Well
end HeatSelection.Switch
