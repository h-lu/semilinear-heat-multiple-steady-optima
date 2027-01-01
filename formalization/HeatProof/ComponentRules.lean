module

public import HeatProof.CutComponents

/-!
# Assembly of the shifted reaction and bounded linear terms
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


namespace Component
variable (p : Component g L K) (q : Component g A B)

def linear (T : Op g) : Component g ‖T‖ 0 where
  field x := T x.1
  grad _ := T.comp (left g)
  pos := norm_nonneg _
  second := le_refl _
  zero := map_zero _
  lip x y := by
    rw [← map_sub]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (fst_le (x-y)) (norm_nonneg _))
  size _ z := (T.le_opNorm z.1).trans (mul_le_mul_of_nonneg_left (fst_le z) (norm_nonneg _))
  change := by intros; simp
  remain := by intro x y _ _ _;rw [← map_sub,ContinuousLinearMap.comp_apply];simp [left]

def plus : Component g (L+A) (K+B) where
  field x := p.field x+q.field x
  grad x := p.grad x+q.grad x
  pos := add_nonneg p.pos q.pos
  second := add_nonneg p.second q.second
  zero := by rw [p.zero,q.zero,add_zero]
  lip x y := by
    rw [add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p.lip x y) (q.lip x y))
  size x z := by
    rw [add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p.size x z) (q.size x z))
  change := by
    intro x y R hx hr z
    rw [add_apply,add_apply,add_sub_add_comm,add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p.change hx hr z) (q.change hx hr z))
  remain := by
    intro x y R hx hr
    rw [add_apply,add_sub_add_comm,add_sub_add_comm,add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p.remain hx hr) (q.remain hx hr))

def scale (r : ℝ) : Component g (|r| * L) (|r| * K) where
  field x := r • p.field x
  grad x := r • p.grad x
  pos := mul_nonneg (abs_nonneg _) p.pos
  second := mul_nonneg (abs_nonneg _) p.second
  zero := by rw [p.zero,smul_zero]
  lip x y := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (p.lip x y) (abs_nonneg _)
  size x z := by
    rw [smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (p.size x z) (abs_nonneg _)
  change := by
    intro x y R hx hr z
    rw [smul_apply,smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc _ K,mul_assoc]
    exact mul_le_mul_of_nonneg_left (p.change hx hr z) (abs_nonneg _)
  remain := by
    intro x y R hx hr
    rw [smul_apply,← smul_sub,← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc _ K,mul_assoc]
    exact mul_le_mul_of_nonneg_left (p.remain hx hr) (abs_nonneg _)

def post (T : Op g) : Component g (‖T‖*L) (‖T‖*K) where
  field x := T (p.field x)
  grad x := T.comp (p.grad x)
  pos := mul_nonneg (norm_nonneg _) p.pos
  second := mul_nonneg (norm_nonneg _) p.second
  zero := by rw [p.zero,map_zero]
  lip x y := by
    rw [← map_sub,mul_assoc]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (p.lip x y) (norm_nonneg _))
  size x z := by
    rw [ContinuousLinearMap.comp_apply,mul_assoc]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (p.size x z) (norm_nonneg _))
  change := by
    intro x y R hx hr z
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← map_sub,mul_assoc _ K,mul_assoc]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (p.change hx hr z) (norm_nonneg _))
  remain := by
    intro x y R hx hr
    rw [ContinuousLinearMap.comp_apply,← map_sub,← map_sub,mul_assoc _ K,mul_assoc]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (p.remain hx hr) (norm_nonneg _))

end Component

end Local
end HeatSelection.Switch
