module

public import HeatProof.CrossingPair

/-!
# Lipschitz derivative of the reduced vector field from the heat graph estimates
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


namespace Spectral
open Datum
namespace Sheet.Jet
variable {D : Datum g} {d : Decay D} {δ L A : ℝ} {P : Sheet d δ L} (j : Jet P A)

def modulus (_j : Jet P A) :=
  ‖coords D‖*(A*smoothFactor d δ*(2*d.coeff δ)+L*(coeff2 d δ*A))

theorem modulus_nn : 0 ≤ j.modulus := by
  have := j.nonneg
  have := P.nonneg
  have := smooth_nn (P := P)
  have := coeff2_nn (P := P)
  have := zero_le_one.trans (d.coeff_large P.pos)
  unfold modulus
  positivity

theorem linear_diff (x y : Phase) :
    ‖j.linear x-j.linear y‖ ≤ j.modulus*‖x-y‖ := by
  have he : j.linear x-j.linear y = (coords D).comp
      (((j.J (P.lift x)-j.J (P.lift y)).comp (j.tangent x))+
        (j.J (P.lift y)).comp (j.tangent x-j.tangent y)) := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [linear,add_apply,sub_apply,
      ContinuousLinearMap.comp_apply,map_add,map_sub]
    abel
  rw [he]
  have hs := j.change (P.lift_sup x y)
  have hj := j.tangent_lip y x
  have hh := (j.J (P.lift x)-j.J (P.lift y)).opNorm_comp_le (j.tangent x)
  have hk := (j.J (P.lift y)).opNorm_comp_le (j.tangent x-j.tangent y)
  have hl := hh.trans (mul_le_mul hs (j.tangent_bound x) (norm_nonneg _)
    ((norm_nonneg _).trans hs))
  have hn := hk.trans (mul_le_mul (j.bounded _) hj (norm_nonneg _) P.nonneg)
  apply ((coords D).opNorm_comp_le _).trans
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hl hn))
    (norm_nonneg _)).trans_eq
  unfold modulus
  ring

end Sheet.Jet
end Spectral
end HeatSelection.Switch
