module

public import HeatProof.ResolventPicone

/-!
# Real bounded pointwise multipliers on the state Hilbert space
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


abbrev Op (g : Geometry) := H g →L[ℝ] H g

def Diagonal (L : Op g) : Prop := ∃ b : Space g → ℝ, ActsAs L b

namespace Diagonal

variable {L M : Op g}

theorem symm (h : Diagonal L) (x y : H g) : ⟪L x,y⟫_ℝ = ⟪x,L y⟫_ℝ :=
  h.choose_spec.symm x y

theorem comm (h : Diagonal L) (h' : Diagonal M) (x : H g) : L (M x) = M (L x) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨m,hm⟩ := h'
  apply Lp.ext
  filter_upwards [hl x,hm x,hl (M x),hm (L x)] with ξ h₁ h₂ h₃ h₄
  rw [h₃,h₄,h₁,h₂,mul_left_comm]

theorem sub (h : Diagonal L) (h' : Diagonal M) : Diagonal (L-M) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨m,hm⟩ := h'
  refine ⟨l-m,fun x => ?_⟩
  filter_upwards [hl x,hm x,Lp.coeFn_sub (L x) (M x)] with ξ ha hb hc
  rw [sub_apply,hc,Pi.sub_apply,ha,hb,Pi.sub_apply,sub_mul]

theorem add (h : Diagonal L) (h' : Diagonal M) : Diagonal (L+M) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨m,hm⟩ := h'
  refine ⟨l+m,fun x => ?_⟩
  filter_upwards [hl x,hm x,Lp.coeFn_add (L x) (M x)] with ξ ha hb hc
  rw [add_apply,hc,Pi.add_apply,ha,hb,Pi.add_apply,add_mul]

theorem smul (h : Diagonal L) (c : ℝ) : Diagonal (c • L) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨c • l,fun x => ?_⟩
  filter_upwards [hl x,Lp.coeFn_smul c (L x)] with ξ ha hb
  rw [smul_apply,hb,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,ha,mul_assoc]

theorem comp (h : Diagonal L) (h' : Diagonal M) : Diagonal (L.comp M) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨m,hm⟩ := h'
  refine ⟨l*m,fun x => ?_⟩
  filter_upwards [hl (M x),hm x] with ξ ha hb
  rw [ContinuousLinearMap.comp_apply,ha,hb,Pi.mul_apply,mul_assoc]

theorem id (g : Geometry) : Diagonal (ContinuousLinearMap.id ℝ (H g)) :=
  ⟨fun _ => 1,fun x => Eventually.of_forall fun ξ => (one_mul (x ξ)).symm⟩

end Diagonal
end HeatSelection.Switch
