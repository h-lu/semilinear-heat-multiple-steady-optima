module

public import HeatProof.InitialPairing

/-!
# Comparing an initial fast passage with a later, smaller one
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


def cutGain := 1+1/P.angle

theorem cutGain_large : 1 ≤ P.cutGain :=
  le_add_of_nonneg_right (div_nonneg zero_le_one P.cpos.le)

def armGain := armFactor P.b P.d P.δ P.a P.τ P.θ

def coverGain := 1+|P.armGain|+6*P.d.coeff P.δ+3*|Sheet.smoothFactor P.d P.δ|

theorem coverGain_large : 1 ≤ P.coverGain := by
  unfold coverGain
  linarith only [P.d.coeff_large P.dpos,abs_nonneg P.armGain,
    abs_nonneg (Sheet.smoothFactor P.d P.δ)]

def liftGain := P.coverGain*P.cutGain

theorem liftGain_large : P.cutGain ≤ P.liftGain :=
  le_mul_of_one_le_left (zero_le_one.trans P.cutGain_large) P.coverGain_large

def rise (r : ℝ) := P.liftGain*Real.exp (P.δ*r)

theorem liftGain_pos : 0 < P.liftGain :=
  (one_pos.trans_le P.cutGain_large).trans_le P.liftGain_large

theorem rise_pos (r : ℝ) : 0 < P.rise r := mul_pos P.liftGain_pos (Real.exp_pos _)

def ballSize (_P : Settings D K) (w : D.Well) := max 1 (3*(K+ceilingN D)/w.ε)

namespace Prepared
variable {P} (h : P.Prepared w)

structure CommonStart (h : P.Prepared w) (T : ℝ) (X : ℝ → E g) (U : ℝ) (Y : ℝ → E g) : Prop where
  one : h.Frame T X
  two : h.Frame U Y
  same : (X 0).1 = (Y 0).1
  spans : P.span w T ≤ P.span w U
  positive : 0 < (h.left T X).2
  entry : h.h.Entry K P.L P.τ P.θ (P.span w T) (P.remote (P.span w T)) X Y
    (h.left T X) (h.left U Y)
  remote : P.remote (P.span w T) ≤ (h.left T X).2
  bound : EntryBound P.L X Y (h.left T X) (h.left U Y) (P.cutGain*(h.left T X).2)

theorem Frame.common {h : P.Prepared w} (i : h.Frame T X) (j : h.Frame U Y)
    (he : (X 0).1 = (Y 0).1) (hl : P.length ≤ P.span w T) (hs : P.span w T ≤ P.span w U)
    (hd : h.Departure false (h.left T X)) (hf : h.Departure false (h.left U Y))
    (hv : (h.left U Y).2 ≤ (h.left T X).2)
    (hr : P.remote (P.span w T) ≤ P.angle/2*‖h.left T X-(w.location false,0)‖) :
    h.CommonStart T X U Y := by
  have hh : P.remote (P.span w T) ≤ (h.left T X).2 := by linarith only [hr,hd.angle]
  have ht : P.span w T ≤ P.overlap w T U := le_min le_rfl hs
  refine ⟨i,j,he,hs,hd.positive,i.entry j i.span_nn ht,hh,
    (i.compare_angle j hl ht hd.inside hf.inside).mono ?_⟩
  rw [he,sub_self,norm_zero,zero_add,abs_of_nonneg (sub_nonneg.mpr hv),cutGain,add_mul,
    one_mul,one_div,← div_eq_inv_mul]
  exact add_le_add hh (div_le_div_of_nonneg_right (sub_le_self _ hf.positive.le) P.cpos.le)

end Prepared

end Settings

end Datum
end HeatSelection.Switch
