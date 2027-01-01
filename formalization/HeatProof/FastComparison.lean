module

public import HeatProof.VelocityOrder

/-!
# Comparison by the velocity at a fast entrance into a saddle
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


structure ComparedFast (h : P.Prepared w) (T : ℝ) (X Y : ℝ → E g) : Prop where
  equal : h.value T X = h.value T Y → X 0 = Y 0
  price : h.value T Y < h.value T X → (h.left T Y).2 < (h.left T X).2
  entry : ‖h.left T X-h.left T Y‖ ≤ 2/P.angle*|(h.left T X).2-(h.left T Y).2|
  exit : ‖h.right T X-h.right T Y‖ ≤ exitFactor P*|h.value T X-h.value T Y|

namespace Linked
variable {h} {R : ℝ} {b : Bool} (i : h.Linked T R X Y) (hr : h.Ready T)
include i hr

theorem fast (hx : h.Departure b (h.left T X)) (hy : h.Departure b (h.left T Y)) :
    h.ComparedFast T X Y := by
  have ha := Angular.launch hr i.one hx hy
  have he := i.compared_inner hr ha ha.nz le_rfl
  have hb := i.angular hr hx.inside hy.inside
  have hl := hb.2
  rw [← mul_div_assoc,← div_mul_eq_mul_div] at hl
  refine ⟨he.equal,?_,hl,he.exit⟩
  intro hh
  by_contra! hn
  rcases hn.eq_or_lt with hm|hm
  · rw [hm,sub_self,abs_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at hl
    unfold value at hh
    rw [hl] at hh
    exact lt_irrefl _ hh
  apply hh.not_ge
  apply le_of_lt (h.narrow.steeper h.flat P.cpos hx.inside hy.inside hx.crossing.le
    hx.positive hm ?_)
  rw [abs_sub_comm (h.left T X).2,abs_of_pos (sub_pos.mpr hm)] at hl
  rw [abs_sub_comm]
  have hc := mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hl) P.cpos.le
  rw [← mul_assoc,mul_div_cancel₀ _ P.cpos.ne'] at hc
  exact hc

end Linked

end Prepared

end Settings

end Datum
end HeatSelection.Switch
