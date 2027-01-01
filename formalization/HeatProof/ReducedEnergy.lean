module

public import HeatProof.HamiltonianDifference

/-!
# Derivative of the Hamiltonian on the invariant graph
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral Local
namespace Datum.Params
variable {D : Datum g} (p : Params D) {a δ : ℝ} {d : Decay D} {X Y : E g}

namespace Valid
variable {p} (h : p.Valid d a δ) {x y u v : Spectral.Phase}


def inside (_h : p.Valid d a δ) (x : Spectral.Phase) := Sheet.smoothFactor d δ*‖x‖ < a

theorem local_bound (hx : h.inside x) : PairBound (h.sheet.lift x) a :=
  (h.sheet.lift_size x).mono hx.le

theorem nearby (hx : h.inside x) : ∀ᶠ y in 𝓝 x, h.inside y :=
  (continuous_const.mul continuous_norm).continuousAt.eventually
    (gt_mem_nhds (show Sheet.smoothFactor d δ*‖x‖ < a from hx))

def gradient (x : Spectral.Phase) : Spectral.Phase →L[ℝ] ℝ :=
  (dual (h.jet.vector x)).comp (h.jet.tangent x)

theorem gradient_eq (x u : Spectral.Phase) :
    h.gradient x u = symp (h.jet.vector x) (h.jet.tangent x u) := rfl

theorem error (hx : h.inside x) (hy : h.inside y) :
    ‖h.energy y-h.energy x-h.gradient x (y-x)‖ ≤
      ((3*p.L a*‖h.sheet.lift y-h.sheet.lift x‖+‖h.jet.vector y-h.jet.vector x‖)*(2*d.coeff δ)+
        2*‖h.jet.vector x‖*(Sheet.Jet.coeff2 d δ*p.K a)*‖y-x‖)*‖y-x‖ := by
  have bx := h.local_bound hx
  have by' := h.local_bound hy
  have hh := h.first_order bx by' (h.dynamics bx) (h.dynamics by')
  have hj := hh.trans (mul_le_mul_of_nonneg_left (h.sheet.lift_bound y x)
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.sheet.nonneg) (norm_nonneg _))
      (norm_nonneg _)))
  rw [Real.norm_eq_abs,energy,energy,h.gradient_eq,add_mul]
  apply (abs_sub_le _ (symp (h.jet.vector x) (h.sheet.lift y-h.sheet.lift x)) _).trans
  apply add_le_add
  · rwa [mul_assoc _ (2*d.coeff δ)]
  rw [← symp_sub]
  apply (symp_norm _ _).trans
  exact (mul_le_mul_of_nonneg_left (h.jet.error x y)
    (mul_nonneg two_pos.le (norm_nonneg (h.jet.vector x)))).trans (le_of_eq (by ring))

theorem derivative (hx : h.inside x) : HasFDerivAt h.energy (h.gradient x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have ht := ((h.sheet.lift_cont.tendsto x).sub
    (tendsto_const_nhds (x := h.sheet.lift x))).norm.const_mul (3*p.L a)
  have hu := ((h.jet.vector_cont.tendsto x).sub (tendsto_const_nhds (x := h.jet.vector x))).norm
  have hv := ((show Tendsto (fun y => y) (𝓝 x) (𝓝 x) from tendsto_id).sub
    (tendsto_const_nhds (x := x))).norm.const_mul
    (2*‖h.jet.vector x‖*(Sheet.Jet.coeff2 d δ*p.K a))
  have hh := (((ht.add hu).mul_const (2*d.coeff δ)).add hv)
  simp only [sub_self,norm_zero,mul_zero,zero_add,zero_mul] at hh
  filter_upwards [h.nearby hx,hh.eventually_lt_const hc] with y hy he
  exact (h.error hx hy).trans (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))

end Valid

end Datum.Params
end HeatSelection.Switch
