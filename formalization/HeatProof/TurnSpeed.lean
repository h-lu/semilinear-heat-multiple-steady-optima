module

public import HeatProof.TurnCone

/-!
# The velocity observation has strictly positive derivative on the turning cone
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


def accel := h.velocity false ∘ h.dynamics

def turnError := ‖h.velocity false‖*h.curvatureBound

theorem turnError_nn : 0 ≤ h.turnError := mul_nonneg (norm_nonneg _) h.curvature_nn

theorem accel_error (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |h.accel x-h.accel y-(w.rate false)^2*(x.1-y.1)| ≤ h.turnError*r*‖x-y‖ := by
  have hh := h.difference_linear (o := saddle w false) (x := x) (y := y)
    (by rw [show saddle w false = 0 from rfl,sub_zero];exact hx : ‖x-saddle w false‖ ≤ r)
    (by rw [show saddle w false = 0 from rfl,sub_zero];exact hy)
  have he := ((h.velocity false).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  rw [map_sub,map_sub,← matrix,h.second_row,Prod.fst_sub,Real.norm_eq_abs] at he
  unfold turnError
  simp only [mul_assoc]
  simpa only [accel,Function.comp_apply,mul_assoc] using he

structure Turning (h : Patch m w d a δ) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ h.extent
  quiet : h.turnError*r*(4*ratio m) ≤ (w.rate false)^2

theorem turning : ∃ r, h.Turning r := by
  have hh : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (hh.const_mul h.turnError).mul_const (4*ratio m)
  rw [mul_zero,zero_mul] at ht
  obtain ⟨r,hr,hk,he⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT h.pos)).and ((hh.eventually_le_const h.pos).and
    (ht.eventually_le_const (sq_pos_of_pos (h.roots false).1.pos)))).exists
  exact ⟨r,hr.1,hk,he⟩

namespace Turning
variable {h} (j : h.Turning r)
include j

theorem bound : 4*(h.turnError*r) ≤ (w.rate false)^2 := by
  have hi := mul_le_mul_of_nonneg_left (ratio_ge m) (mul_nonneg h.turnError_nn j.pos.le)
  linarith only [hi,j.quiet]

theorem speed (hx : InCone m r x) :
    (w.rate false)^2/2*x.1 ≤ h.accel x := by
  have hh := h.accel_error hx.2.1 (show ‖(0:Spectral.Phase)‖ ≤ r by rw [norm_zero];exact j.pos.le)
  have he : h.accel 0 = 0 := by
    rw [accel,Function.comp_apply,show h.dynamics 0 = 0 from h.equilibrium false,map_zero]
  rw [he,sub_zero,Prod.fst_zero,sub_zero,sub_zero] at hh
  have hi := mul_le_mul_of_nonneg_left hx.2.2 (mul_nonneg h.turnError_nn j.pos.le)
  linarith only [abs_le.mp hh,hi,mul_le_mul_of_nonneg_right j.quiet hx.1.le,
    mul_nonneg (sq_nonneg (w.rate false)) hx.1.le]

theorem accel_pos (hx : InCone m r x) : 0 < h.accel x :=
  (mul_pos (half_pos (sq_pos_of_pos (h.roots false).1.pos)) hx.1).trans_le (j.speed hx)

end Turning

end Datum.Bounds.Patch
end HeatSelection.Switch
