module

public import HeatProof.FastForm

/-!
# Separate quadratic bounds for the two endpoint traces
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

namespace Datum
variable (D : Datum g) {X Y Z F : E g} {V : Mat g} {r s t : ℝ}


theorem form_norm (B : Form g) (X Y : E g) : |B X Y| ≤ ‖B‖ * ‖X‖ * ‖Y‖ := by
  rw [← Real.norm_eq_abs]
  exact B.le_opNorm₂ _ _

theorem form_quad (B : Form g) (X : E g) : |B X X| ≤ ‖B‖ * ‖X‖^2 := by
  rw [sq,← mul_assoc]
  exact form_norm _ _ _

theorem form_force (B : Form g) (X Y F : E g) :
    rateForm B X Y - ‖X‖^2 - ‖B‖^2*‖F‖^2 ≤ rateForm B X (Y+F) := by
  rw [rateForm,rateForm,map_add,map_add,add_apply]
  have ha := (neg_le_abs _).trans (form_norm B X F)
  have hb := (neg_le_abs _).trans (form_norm B F X)
  linarith only [ha,hb,sq_nonneg (‖X‖-‖B‖*‖F‖)]

structure TraceForms where
  left : Form g
  right : Form g
  sum : ∀ X, ‖X‖^2 ≤ right X X - left X X
  state : ∀ ⦃X Y⦄, Graph D.ref X Y → D.IsFast X → 4*‖X‖^2 ≤ rateForm left X Y
  adjoint : ∀ ⦃X Y⦄, Graph D.ref X Y → D.IsFast X → 4*‖X‖^2 ≤ rateForm right X Y

theorem state_lower (h : Graph D.ref X Y) :
    ⟪X.1,Y.1⟫_ℝ ≤ ‖X‖^2 := by
  apply (D.state_pair h).trans
  apply (sub_le_self _ (sq_nonneg _)).trans
  apply ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
  rw [sq]
  exact mul_le_mul (norm_fst_le X) ((inside_le D.hg _).trans (norm_snd_le X))
    (norm_nonneg _) (norm_nonneg _)

theorem adjoint_lower (h : Graph D.ref X Y) :
    -⟪X.2,Y.2⟫_ℝ ≤ ‖D.coupling‖ * ‖X‖^2 := by
  have ht := D.adj_pair h
  have hf := (le_abs_self _).trans (abs_real_inner_le_norm X.2 (D.coupling X.1))
  have ha := hf.trans (mul_le_mul (norm_snd_le X) ((D.coupling.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le X) (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _))
  linarith only [ht,ha,sq_nonneg ‖X.2‖]

theorem forms : Nonempty D.TraceForms := by
  obtain ⟨B,c,hc,h⟩ := D.fast_form
  let k := (6+2*‖D.coupling‖)/c
  have hk : 0 < k := by unfold k; positivity
  have hn {X Y : E g} (hg : Graph D.ref X Y) (hx : D.IsFast X) :
      (6+2*‖D.coupling‖)*‖X‖^2 ≤ k * rateForm B X Y := by
    have he := mul_le_mul_of_nonneg_left (h hg hx) hk.le
    rwa [← mul_assoc,show k*c=6+2*‖D.coupling‖ from div_mul_cancel₀ _ hc.ne'] at he
  refine ⟨⟨k • B-stateForm g,k • B+dualForm g,?_,?_,?_⟩⟩
  · intro X
    simp only [add_apply,sub_apply,dualForm_eq,stateForm_eq,real_inner_self_eq_norm_sq]
    rcases le_total ‖X.1‖ ‖X.2‖ with h'|h'
    · rw [Prod.norm_def,max_eq_right h'];linarith only [sq_nonneg ‖X.1‖]
    rw [Prod.norm_def,max_eq_left h'];linarith only [sq_nonneg ‖X.2‖]
  · intro X Y hg hx
    have he := hn hg hx
    simp only [rateForm,sub_apply,smul_apply,smul_eq_mul,stateForm_eq] at he ⊢
    rw [real_inner_comm X.1 Y.1]
    linarith only [he,D.state_lower hg,mul_nonneg (norm_nonneg D.coupling) (sq_nonneg ‖X‖)]
  intro X Y hg hx
  have he := hn hg hx
  simp only [rateForm,add_apply,smul_apply,smul_eq_mul,dualForm_eq] at he ⊢
  rw [real_inner_comm X.2 Y.2]
  linarith only [he,D.adjoint_lower hg,sq_nonneg ‖X‖]

end Datum
end HeatSelection.Switch
