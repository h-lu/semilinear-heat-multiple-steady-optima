module

public import HeatProof.GroundAxis

/-!
# Secants of the reaction and its first derivative
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


def secant (x : ℝ) := x/(root x+1)
def shrink (x : ℝ) := 1/root x

theorem secant_cont : Continuous secant :=
  continuous_id.div (root_diff.continuous.add continuous_const)
    (fun x => (add_pos (root_pos x) one_pos).ne')

theorem shrink_cont : Continuous shrink :=
  continuous_const.div root_diff.continuous fun x => (root_pos x).ne'

theorem secant_shape (x : ℝ) : secant x * x = shape x := by
  rw [secant,div_mul_eq_mul_div,← sq,div_eq_iff (add_pos (root_pos _) one_pos).ne']
  exact (shape_mul x).symm

theorem secant_sq (x : ℝ) : secant x^2 = shape x / (root x+1) := by
  rw [secant,div_pow,← shape_mul x,pow_two (root x+1),mul_div_mul_right _
    _ (add_pos (root_pos _) one_pos).ne']

theorem secant_bound (x : ℝ) : |secant x| ≤ 1 := by
  rw [secant,abs_div,abs_of_pos (add_pos (root_pos _) one_pos),
    div_le_iff₀ (add_pos (root_pos _) one_pos),one_mul]
  nlinarith only [root_sq x,sq_abs x,root_ge x]

theorem secant_le (x : ℝ) : |secant x| ≤ |x| := by
  rw [secant,abs_div,abs_of_pos (add_pos (root_pos _) one_pos)]
  exact div_le_self (abs_nonneg _) (le_add_of_nonneg_left (root_pos _).le)

theorem shrink_slope (x : ℝ) : shrink x * x = slope x := by
  rw [shrink,slope,div_mul_eq_mul_div,one_mul]

theorem shrink_bound (x : ℝ) : |shrink x| ≤ 1 := by
  rw [shrink,abs_div,abs_one,abs_of_pos (root_pos _)]
  exact div_le_self zero_le_one (root_ge _)

structure Coeff where
  value : ℝ → ℝ
  cont : Continuous value
  bound : ∀ x, |value x| ≤ 1

def K : Coeff := ⟨secant,secant_cont,secant_bound⟩
def L : Coeff := ⟨shrink,shrink_cont,shrink_bound⟩

namespace Coeff
variable (s : Coeff) (a x : H g)

def op : Op g :=
  (multiply_exists (b := fun ξ => s.value (a ξ))
    (s.cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable a))
    (Eventually.of_forall fun _ => s.bound _)).choose

theorem acts : ActsAs (s.op a) (fun ξ => s.value (a ξ)) :=
  (multiply_exists (b := fun ξ => s.value (a ξ))
    (s.cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable a))
    (Eventually.of_forall fun _ => s.bound _)).choose_spec

theorem diag : Diagonal (s.op a) := ⟨_,s.acts a⟩

theorem norm : ‖s.op a x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [s.acts a x] with ξ he
  rw [he,norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (s.bound _)

end Coeff

theorem secant_action (a : H g) : K.op a a = Shape a := by
  apply Lp.ext
  filter_upwards [K.acts a a,Shape_ae a] with ξ he hf
  rw [he,hf]
  exact secant_shape _

theorem shrink_action (a : H g) : L.op a a = Slope a := by
  apply Lp.ext
  filter_upwards [L.acts a a,Slope_ae a] with ξ he hf
  rw [he,hf]
  exact shrink_slope _

end HeatSelection.Switch
