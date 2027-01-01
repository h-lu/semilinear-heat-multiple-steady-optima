module

public import HeatProof.AngularPrice

/-!
# Endpoint estimates for two optima, including a possible exceptional entry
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


def priceFactor (P : Settings D K) := 2*(8/D.inertia)/P.angle
def exitFactor (P : Settings D K) := 1/P.f + priceFactor P + 2/P.e

theorem priceFactor_pos (P : Settings D K) : 0 < priceFactor P := by
  have := P.cpos
  have := D.inertia_pos
  unfold priceFactor
  positivity

theorem exitFactor_pos (P : Settings D K) : 0 < exitFactor P := by
  have := priceFactor_pos P
  have := P.fpos
  have := P.epos
  unfold exitFactor
  positivity

structure Compared (h : P.Prepared w) (T : ℝ) (X Y : ℝ → E g) (C : ℝ) : Prop where
  entry : EntryBound P.L X Y (h.left T X) (h.left T Y) (C*|h.value T X-h.value T Y|)
  exit : ‖h.right T X-h.right T Y‖ ≤ exitFactor P*|h.value T X-h.value T Y|

theorem Compared.equal {h : P.Prepared w} (i : h.Compared T X Y c) (he : h.value T X=h.value T Y) :
    X 0 = Y 0 := by
  have hh := i.entry.1 _ (left_mem_Icc.mpr P.lpos.le)
  rwa [he,sub_self,abs_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at hh

namespace Linked
variable {h} {R M : ℝ} (i : h.Linked T R X Y) (hr : h.Ready T)
include i hr

theorem compared_outer (hx : P.R/2 < ‖h.left T X‖) : h.Compared T X Y (2/P.e) := by
  have hh := i.outer hr hx
  rw [← mul_div_assoc,← div_mul_eq_mul_div] at hh
  refine ⟨hh,?_⟩
  have he := (i.remote_bound hr.last hr.small hh).trans (mul_le_of_le_one_left
    (show 0 ≤ 2/P.e*|h.value T X-h.value T Y| by have := P.epos;positivity)
    (hr.absorb.trans (by norm_num)))
  refine ((le_max_right _ _).trans (i.near_exit hr.last)).trans ?_
  have hp := P.fpos
  unfold exitFactor
  rw [add_mul,add_mul,div_mul_eq_mul_div,one_mul]
  linarith only [he,mul_nonneg (priceFactor_pos P).le (abs_nonneg (h.value T X-h.value T Y))]

theorem compared_inner (ha : h.Angular T (h.left T X) (h.left T Y)) (hc : 0 < c)
    (ht : c ≤ |(h.left T X).2|) : h.Compared T X Y (priceFactor P/c) := by
  let V := 2*(|(h.left T X).2-(h.left T Y).2|/P.angle)
  have hv : 0 ≤ V := by have := P.cpos;unfold V;positivity
  have he : |(h.left T X).2| * V ≤ priceFactor P*|h.value T X-h.value T Y| := by
    have hp := P.cpos
    unfold V priceFactor
    rw [div_mul_eq_mul_div,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [i.speed_price hr ha]) hp.le
  have hh := i.angular hr ha.left ha.right
  refine ⟨hh.mono ?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀' hc]
    exact (mul_le_mul_of_nonneg_right ht hv).trans he
  have ha' := (i.remote_bound hr.last hr.small hh).trans
    ((mul_le_mul_of_nonneg_right ha.far hv).trans he)
  refine ((le_max_right _ _).trans (i.near_exit hr.last)).trans ?_
  unfold exitFactor
  rw [add_mul,add_mul,div_mul_eq_mul_div,one_mul]
  exact (add_le_add ha' le_rfl).trans ((add_comm _ _).trans_le (le_add_of_nonneg_right
    (by have := P.epos;positivity)))

end Linked

end Prepared

end Settings

end Datum
end HeatSelection.Switch
