module

public import HeatProof.PhaseTaylor

/-!
# A basis from the two true simple real heat poles
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}


def eigen (i : Bool) (s : ℝ) := w.unchart (coords D (D.branch (w.V i) s))

def tangentAt (i : Bool) := (h.jet.tangent (Well.Fitted.center w i)).comp w.chart

theorem modes (i : Bool) :
    let r := w.rate i
    let x := eigen (w := w) i (-r)
    let y := eigen (w := w) i r
    x.1*y.2-x.2*y.1 ≠ 0 ∧ h.matrix i x = (-r) • x ∧ h.matrix i y = r • y := by
  obtain ⟨hr,hs⟩ := h.roots i
  obtain ⟨ha,hb,hc,hd⟩ := h.fit.branches hr hs
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have hh := symp_plane (h.tangentAt i) (eigen (w := w) i (-(w.rate i)))
      (eigen (w := w) i (w.rate i))
    intro he
    rw [he,mul_zero] at hh
    simp only [tangentAt,ContinuousLinearMap.comp_apply,eigen,w.chart_unchart h.head,
      jet,ha,hb] at hh
    exact hr.cross.ne' hh
  · simp only [matrix,jacobian,saddle,eigen,ContinuousLinearMap.comp_apply,w.chart_site,
      w.chart_unchart h.head,jet,hd,map_smul]
  simp only [matrix,jacobian,saddle,eigen,ContinuousLinearMap.comp_apply,w.chart_site,
    w.chart_unchart h.head,jet,hc,map_smul]

theorem spanning (p : Dial) (hx : p x = 0) (hy : p y = 0)
    (hne : x.1*y.2-x.2*y.1 ≠ 0) (z : Spectral.Phase) : p z = 0 := by
  have he : (x.1*y.2-x.2*y.1) • z =
      (z.1*y.2-z.2*y.1) • x + (x.1*z.2-x.2*z.1) • y := by
    apply Prod.ext
    · change (x.1*y.2-x.2*y.1)*z.1 = (z.1*y.2-z.2*y.1)*x.1 + (x.1*z.2-x.2*z.1)*y.1
      ring
    change (x.1*y.2-x.2*y.1)*z.2 = (z.1*y.2-z.2*y.1)*x.2 + (x.1*z.2-x.2*z.1)*y.2
    ring
  have hj := congrArg p he
  rw [map_smul,map_add,map_smul,map_smul,hx,hy,smul_zero,smul_zero,add_zero,smul_eq_mul] at hj
  exact (mul_eq_zero.mp hj).resolve_left hne

end Datum.Bounds.Patch
end HeatSelection.Switch
