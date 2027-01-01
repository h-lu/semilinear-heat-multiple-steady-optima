module

public import HeatProof.CutProfiles

/-!
# Multiplication and scalar substitution on the spatial Hilbert space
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


theorem bound_nn (hg : Allowed g) (hb : BoundedBy u R) : 0 ≤ R := by
  have : NeZero (dx g) := ⟨fun he => by simpa [he] using dx_pos hg⟩
  obtain ⟨ξ,hξ⟩ := Eventually.exists hb
  exact (abs_nonneg _).trans hξ

theorem pair_nn (hg : Allowed g) (hb : PairBound X R) : 0 ≤ R := bound_nn hg hb.1

theorem act_size {m : Space g → ℝ} {T : Op g} (ht : ActsAs T m)
    (hb : ∀ᵐ ξ ∂dx g, |m ξ| ≤ R) (u : H g) : ‖T u‖ ≤ R*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ht u,hb] with ξ he hξ
  rw [he,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)

theorem act_change {m n : Space g → ℝ} {T S : Op g} (ht : ActsAs T m) (hs : ActsAs S n)
    (hb : ∀ᵐ ξ ∂dx g, |m ξ-n ξ| ≤ R) (u : H g) : ‖T u-S u‖ ≤ R*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ht u,hs u,hb,Lp.coeFn_sub (T u) (S u)] with ξ he he' hξ hf
  rw [hf,Pi.sub_apply,he,he',← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)

namespace Profile
variable (p : Profile L K)

def field (u : H g) : H g := p.lip.compLp p.zero u

theorem val_ae (u : H g) : ∀ᵐ ξ ∂dx g, p.field u ξ = p.val (u ξ) :=
  p.lip.coeFn_compLp p.zero _

@[simp] theorem field_zero : p.field (0 : H g) = 0 := p.lip.compLp_zero _

def op (u : H g) : Op g :=
  (multiply_exists (b := fun ξ => p.grad (u ξ))
    (p.grad_lip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun _ => p.slope _)).choose

theorem op_ae (u : H g) : ActsAs (p.op u) (fun ξ => p.grad (u ξ)) :=
  (multiply_exists (b := fun ξ => p.grad (u ξ))
    (p.grad_lip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun _ => p.slope _)).choose_spec

theorem lipschitz (u v : H g) : ‖p.field u-p.field v‖ ≤ L*‖u-v‖ :=
  (p.lip.lipschitzWith_compLp (p := 2) (μ := dx g) p.zero).norm_sub_le u v

theorem size (u h : H g) : ‖p.op u h‖ ≤ L*‖h‖ :=
  act_size (p.op_ae u) (Eventually.of_forall fun _ => p.slope _) h

theorem op_change (hb : BoundedBy (u-v) R) (h : H g) :
    ‖p.op u h-p.op v h‖ ≤ K*R*‖h‖ := by
  apply act_change (p.op_ae u) (p.op_ae v)
  filter_upwards [hb,Lp.coeFn_sub u v] with ξ hξ he
  rw [he,Pi.sub_apply] at hξ
  exact (p.change _ _).trans (mul_le_mul_of_nonneg_left hξ p.second)

theorem error (hb : BoundedBy (u-v) R) :
    ‖p.field u-p.field v-p.op v (u-v)‖ ≤ K*R*‖u-v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hb,p.val_ae u,p.val_ae v,p.op_ae v (u-v),
    Lp.coeFn_sub u v,Lp.coeFn_sub (p.field u) (p.field v),
    Lp.coeFn_sub (p.field u-p.field v) (p.op v (u-v))] with ξ hξ hu hv he hx hy hz
  rw [hx,Pi.sub_apply] at hξ
  rw [hz,Pi.sub_apply,hy,Pi.sub_apply,hu,hv,he,hx,Pi.sub_apply,Real.norm_eq_abs,Real.norm_eq_abs]
  exact p.remain hξ

end Profile

end Local
end HeatSelection.Switch
