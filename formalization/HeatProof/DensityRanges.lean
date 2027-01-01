module

public import HeatProof.DensityIntegral

/-!
# Two integrated bounds uniform in the tuned parameters
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Bounds
variable {D : Datum g} {b : Bounds D} {w : D.Well} {X Z : H g}


def ceilingN (D : Datum g) := D.threshold * D.weight_bound.choose

theorem ceilingN_pos (D : Datum g) : 0 < ceilingN D :=
  mul_pos D.threshold_pos D.weight_bound.choose_spec.1

theorem n_upper (w : D.Well) : ∀ᵐ ξ ∂dx g, w.n ξ ≤ ceilingN D :=
  D.weight_bound.choose_spec.2.mono fun _ h => mul_le_mul w.l_lt.le
    ((le_abs_self _).trans h) (D.pos _) D.threshold_pos.le

def error (b : Bounds D) (w : D.Well) := ceilingN D*(size g*w.d)+6*(w.ε*b.top)

namespace Fits
variable (h : b.Fits w)
include h

theorem v_bound : ∀ᵐ ξ ∂dx g, |w.v ξ| ≤ w.ε*b.top := by
  filter_upwards [h.bounds] with ξ hh
  rw [Well.v,abs_mul,abs_of_pos w.ep]
  exact mul_le_mul_of_nonneg_left hh.2 w.ep.le

theorem total_error : ∀ᵐ ξ ∂dx g, w.n ξ * |w.a ξ|+6*|w.v ξ| ≤ b.error w := by
  filter_upwards [n_upper w,h.v_bound,w.bounded] with ξ hn hv ha
  exact add_le_add (mul_le_mul hn ha (abs_nonneg _) (ceilingN_pos D).le)
    (mul_le_mul_of_nonneg_left hv (by norm_num))

variable {δ α τ : ℝ}

theorem small (x : H g) (hz : |w.coord x| ≤ δ)
    (hx : size g * w.d ≤ 1/2) (hδ : δ * size g ≤ 1)
    (he : b.error w + ceilingN D*(δ*size g) ≤ α) :
    (w.coord x*(w.coord x-w.d))^2 *
      (1/36*w.fourth-3*α*(size g)^2*‖w.A‖^2) - 2*α*‖w.off x‖^2 ≤ w.loss x := by
  apply h.integrate (j := Loss.adjustment (w.coord x) w.d)
  filter_upwards [w.a_ae,w.S_le,w.off_ae x,w.bounded,w.A_sup,n_upper w,h.total_error]
    with ξ ha hs ho hb hA hn ht
  have hh : |w.coord x * w.A ξ| ≤ δ*size g := by
    rw [abs_mul]
    exact mul_le_mul hz hA (abs_nonneg _) ((abs_nonneg _).trans hz)
  have hu := mul_le_mul hn hh (abs_nonneg _) (ceilingN_pos D).le
  rw [Well.density,Well.density,ho,ha]
  rw [ha] at hb ht
  have hl := Loss.local_bound w.d_pos (w.n_nn ξ) (hb.trans hx) (hh.trans hδ)
    (v := w.v ξ) (α := α) (by linarith only [ht,he,hu]) hA hs (x ξ)
  linarith only [hl]

theorem large (x : H g) (hδ : 0 < δ) (hz : δ ≤ |w.coord x|) (ht : 0 ≤ τ)
    (ht' : τ ≤ 1) :
    (w.coord x)^2 * (τ*Loss.saturation δ (size g)/2*w.fourth-2*b.error w*‖w.A‖^2) -
      (τ*ceilingN D+2*b.error w)*‖w.off x‖^2 ≤ w.loss x := by
  apply h.integrate (j := 0)
  filter_upwards [w.S_le,w.off_ae x,w.A_sup,n_upper w,h.total_error]
    with ξ hs ho hA hn he
  have hl := Loss.large_bound (w.n_nn ξ) hn hδ hz hA hs ht ht' (x := w.a ξ)
    (v := w.v ξ) (η := b.error w) (by linarith only [he,abs_nonneg (w.v ξ)]) (x ξ)
  rw [Well.density,Well.density,ho]
  linarith only [hl]

end Fits
end Datum.Bounds
end HeatSelection.Switch
