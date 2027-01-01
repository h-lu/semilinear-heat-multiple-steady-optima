module

public import HeatProof.ArmDifference

/-!
# Two central comparisons on the common part of their time intervals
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

variable {τ L U K T M R : ℝ} {X Y : ℝ → E g} {z : ℝ → Spectral.Phase}

variable {θ A B : ℝ}


structure Together (h : Patch m w d a δ) (τ θ s : ℝ) (X Y : ℝ → E g)
    (x y : Spectral.Phase) (R : ℝ) : Prop where
  first : h.Arm τ s X x
  second : h.Arm τ s Y y
  rates : h.Rates τ θ
  far : ‖X s-Y s-(h.shadow x s-h.shadow y s)‖ ≤ R*Real.exp (-θ*|s|)

def farScale (τ θ s A : ℝ) := A*Real.exp (-(τ-θ)*|s|)

theorem far_cancel (τ θ s A : ℝ) :
    farScale τ θ s A * Real.exp (-θ*|s|) = A*Real.exp (-τ*|s|) := by
  rw [farScale,mul_assoc,← Real.exp_add]
  ring_nf

theorem Arm.together {h : Patch m w d a δ} (i : h.Arm τ s X x) (j : h.Arm τ s Y y)
    (u : h.Rates τ θ) :
    h.Together τ θ s X Y x y (farScale τ θ s (2*tracker b d δ a τ)) := by
  refine ⟨i,j,u,?_⟩
  rw [far_cancel,show X s-Y s-(h.shadow x s-h.shadow y s) =
    (X s-h.shadow x s)-(Y s-h.shadow y s) by abel]
  apply (norm_sub_le _ _).trans
  linarith only [i.close _ right_mem_uIcc,j.close _ right_mem_uIcc]

namespace Together
variable {h} (u : h.Together τ θ s X Y x y R)
include u

theorem nonneg : 0 ≤ R :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans u.far) (Real.exp_pos _)

theorem mono (he : R ≤ M) : h.Together τ θ s X Y x y M :=
  ⟨u.first,u.second,u.rates,u.far.trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)⟩

theorem estimate (he : ‖X 0-Y 0‖ ≤ M) (hx : ‖x-y‖ ≤ M) (hm : R ≤ M) (ht : t ∈ uIcc 0 s) :
    ‖X t-Y t-(h.shadow x t-h.shadow y t)‖ ≤ armFactor b d δ a τ θ*M*Real.exp (-θ*|t|) :=
  u.first.tracking u.second u.rates he hx (u.mono hm).far ht

theorem large : 1 ≤ armFactor b d δ a τ θ := by
  have hh := (tracker_pos b d δ h.fit.positive u.first.pos).le
  have hi : 1 ≤ Sheet.Jet.inwardFactor D 1 (tracker b d δ a τ) := by
    unfold Sheet.Jet.inwardFactor
    linarith only [norm_nonneg D.fast,norm_nonneg (coords D),hh]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num) (d.local_large u.rates.track.1)) (one_le_mul_of_one_le_of_one_le hi
      h.shadow_large)

theorem norm_le (he : ‖X 0-Y 0‖ ≤ M) (hx : ‖x-y‖ ≤ M) (hm : R ≤ M) (ht : t ∈ uIcc 0 s) :
    ‖X t-Y t‖ ≤ (armFactor b d δ a τ θ+6*d.coeff δ)*M*Real.exp (δ*|t|) := by
  apply (norm_le_norm_sub_add _ (h.shadow x t-h.shadow y t)).trans
  rw [add_mul,add_mul]
  refine add_le_add ((u.estimate he hx hm ht).trans ?_) ((h.shadow_bound _ _ _).trans ?_)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      ((neg_nonpos.mpr u.rates.track.1.le).trans h.planeLift.pos.le) (abs_nonneg _)))
      (mul_nonneg (zero_le_one.trans u.large) (u.nonneg.trans hm))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (mul_nonneg
    (by norm_num) (zero_le_one.trans (d.coeff_large h.planeLift.pos)))) (Real.exp_pos _).le

end Together

end Datum.Bounds.Patch
end HeatSelection.Switch
