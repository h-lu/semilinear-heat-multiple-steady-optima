module

public import HeatProof.EnergyLipschitz

/-!
# Elimination of the remote boundary term for simultaneous comparisons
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
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}

namespace Prepared
variable {P} (h : P.Prepared w)


def amplification := 1+12*D.inertia*h.h.extent/P.f
def fraction (T : ℝ) := 2*|attenuation P w T| * h.amplification

theorem amplification_ge : 1 ≤ h.amplification := by
  have := D.inertia_pos
  have := P.fpos
  have := h.h.pos
  exact le_add_of_nonneg_right (by positivity)

theorem fraction_nn (T : ℝ) : 0 ≤ h.fraction T :=
  mul_nonneg (by positivity) (zero_le_one.trans h.amplification_ge)

namespace Linked
variable {h} {R M : ℝ} (i : h.Linked T R X Y)
include i

theorem near_exit (hs : P.last ≤ P.span w T) :
    max ‖X (P.finish w T)-Y (P.finish w T)‖ ‖h.right T X-h.right T Y‖ ≤
      R+|h.value T X-h.value T Y|/P.f :=
  i.one.far_estimate i.two hs i.exit

theorem remote_bound (hs : P.last ≤ P.span w T) (ht : |attenuation P w T| ≤ 1/2)
    (hm : EntryBound P.L X Y (h.left T X) (h.left T Y) M) : R ≤ h.fraction T*M := by
  have hn := (norm_nonneg _).trans hm.2
  have hj := le_mul_of_one_le_left hn h.amplification_ge
  have hk := i.nonneg
  have he := h.flat.cost_lip i.one.left_inside i.two.left_inside
  have hb : |h.value T X-h.value T Y|/P.f ≤ h.amplification*M := by
    rw [amplification,add_mul,one_mul,div_mul_eq_mul_div]
    refine le_trans ?_ (le_add_of_nonneg_left hn)
    exact div_le_div_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left hm.2
      (by have := h.h.pos; have := D.inertia_pos; positivity))) P.fpos.le
  have hc := i.coupling (le_add_of_nonneg_right (hn.trans hj))
    (hm.mono (hj.trans (le_add_of_nonneg_left hk)))
    ((i.near_exit hs).trans (add_le_add le_rfl hb))
  have ha := hc.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg hk (hn.trans hj)))
  unfold fraction
  linarith only [ha,mul_le_mul_of_nonneg_right ht hk]

end Linked

end Prepared

end Settings

end Datum
end HeatSelection.Switch
