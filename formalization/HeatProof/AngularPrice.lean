module

public import HeatProof.ReadyCuts

/-!
# Recovering a scaled vertical separation from the energy difference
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


structure Angular (h : P.Prepared w) (T : ℝ) (x y : Spectral.Phase) : Prop where
  left : ‖x‖ ≤ P.R
  right : ‖y‖ ≤ P.R
  level : |wellsProduct w x.1| ≤ 2*ratio P.m*|x.2|
  sign : 0 ≤ y.2*x.2
  nz : 0 < |x.2|
  far : h.fraction T ≤ |x.2|

theorem Angular.launch {h : P.Prepared w} {b : Bool} (hr : h.Ready T)
    (i : h.Frame T X) (hx : h.Departure b (h.left T X)) (hy : h.Departure b y) :
    h.Angular T (h.left T X) y := by
  refine ⟨hx.inside,hy.inside,?_,(mul_pos hy.positive hx.positive).le,
    abs_pos.mpr hx.positive.ne',hr.near X i b hx⟩
  have he := h.flat.above (i.leg.pos_le i.start) (i.leg.vel_le i.start) hx.crossing.le
  exact he.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (ratio_pos P.m).le one_le_two) (abs_nonneg _))

namespace Linked
variable {h} {R M : ℝ} (i : h.Linked T R X Y) (hr : h.Ready T)
    (ha : h.Angular T (h.left T X) (h.left T Y))
include i hr ha

theorem speed_price :
    |(h.left T X).2| * |(h.left T X).2-(h.left T Y).2| ≤ 8/D.inertia*|h.value T X-h.value T Y| := by
  let x := h.left T X
  let y := h.left T Y
  have hh := h.narrow.tilt h.flat (show |x.1| ≤ P.R from (norm_fst_le x).trans ha.left)
    (show |y.1| ≤ P.R from (norm_fst_le y).trans ha.right)
    (show |x.2| ≤ P.R from (norm_snd_le x).trans ha.left)
    (show |y.2| ≤ P.R from (norm_snd_le y).trans ha.right) ha.level ha.sign
  have hu : |y.1-x.1| ≤ 2*(|y.2-x.2|/P.angle) := by
    rw [abs_sub_comm,abs_sub_comm y.2]
    exact (norm_fst_le (x-y)).trans (i.angular hr ha.left ha.right).2
  have hp := P.cpos
  have hd := D.inertia_pos
  have hb := mul_le_mul h.narrow.slope hu (abs_nonneg _) (by positivity)
  rw [show P.angle/4*(2*(|y.2-x.2|/P.angle))=|y.2-x.2|/2 from by field_simp;ring] at hb
  change |x.2| * |x.2-y.2| ≤ 8/D.inertia*|h.h.energy x-h.h.energy y|
  rw [abs_sub_comm x.2,abs_sub_comm (h.h.energy x),div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [hh,mul_le_mul_of_nonneg_left hb
    (show 0 ≤ D.inertia*(|y.2|+|x.2|) by positivity),
    show 0 ≤ D.inertia*|y.2| * |y.2-x.2| by positivity]

end Linked

end Prepared

end Settings

end Datum
end HeatSelection.Switch
