module

public import HeatProof.ProfileField

/-!
# Uniformly bounded factors in the shifted adjoint term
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

namespace Local
variable {a b c x y r L K A M : ℝ}

variable {u v h k : H g} {X Y Z : E g} {R B : ℝ}


def capOp (v : H g) : Op g :=
  (multiply_exists (b := fun ξ => saturate (v ξ))
    (capped.lip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
    (Eventually.of_forall fun _ => saturate_bound _)).choose

theorem cap_ae (v : H g) : ActsAs (capOp v) (fun ξ => saturate (v ξ)) :=
  (multiply_exists (b := fun ξ => saturate (v ξ))
    (capped.lip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
    (Eventually.of_forall fun _ => saturate_bound _)).choose_spec

theorem cap_size (v h : H g) : ‖capOp v h‖ ≤ 2*‖h‖ :=
  act_size (cap_ae v) (Eventually.of_forall fun _ => saturate_bound _) _

theorem cap_change (hv : BoundedBy (v-u) R) (h : H g) :
    ‖capOp v h-capOp u h‖ ≤ R*‖h‖ := by
  apply act_change (cap_ae v) (cap_ae u)
  filter_upwards [hv,Lp.coeFn_sub v u] with ξ hξ he
  rw [he,Pi.sub_apply] at hξ
  have hh := capped.lip.dist_le_mul (v ξ) (u ξ)
  rw [Real.dist_eq,Real.dist_eq] at hh
  exact hh.trans ((one_mul _).le.trans hξ)

theorem slope_change (hv : BoundedBy (v-u) R) (h : H g) :
    ‖multSlope v h-multSlope u h‖ ≤ R*‖h‖ := by
  apply act_change (multSlope_ae v) (multSlope_ae u)
  filter_upwards [hv,Lp.coeFn_sub v u] with ξ hξ he
  rw [he,Pi.sub_apply] at hξ
  have hh := slope_lip.dist_le_mul (v ξ) (u ξ)
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at hh
  exact hh.trans hξ

theorem exchange (u v : H g) : multSlope u (capped.field v) = capOp v (tangent.field u) := by
  apply Lp.ext
  filter_upwards [multSlope_ae u (capped.field v),capped.val_ae v,
    cap_ae v (tangent.field u),tangent.val_ae u] with ξ he hv hh hu
  rw [he,hv,hh,hu,mul_comm]
  rfl

def prodTerm (X : E g) := multSlope X.1 (capped.field X.2)

theorem fst_le (X : E g) : ‖X.1‖ ≤ ‖X‖ := le_max_left _ _
theorem snd_le (X : E g) : ‖X.2‖ ≤ ‖X‖ := le_max_right _ _

@[simp] theorem prod_zero : prodTerm (0 : E g) = 0 := by
  rw [prodTerm,Prod.snd_zero,Profile.field_zero,map_zero]

theorem prod_lip (X Y : E g) : ‖prodTerm X-prodTerm Y‖ ≤ 3*‖X-Y‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (multSlope X.1 (capped.field Y.2)) _).trans
  rw [prodTerm,prodTerm,← map_sub,exchange,exchange,← map_sub]
  have h₁ := (multSlope_norm X.1 _).trans (capped.lipschitz X.2 Y.2)
  have h₂ := (cap_size Y.2 _).trans (mul_le_mul_of_nonneg_left
    (tangent.lipschitz X.1 Y.1) two_pos.le)
  have ha : ‖X.1-Y.1‖ ≤ ‖X-Y‖ := fst_le (X-Y)
  have hb : ‖X.2-Y.2‖ ≤ ‖X-Y‖ := snd_le (X-Y)
  linarith only [ha,hb,h₁,h₂]

end Local
end HeatSelection.Switch
