module

public import HeatProof.CutoffLimits

/-!
# Hamiltonian in the actual shifted state and adjoint variables
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral Local
namespace Datum.Params
variable {D : Datum g} (p : Params D) {a δ : ℝ} {d : Decay D} {X Y : E g}


variable {V W Z : E g}

def Dynamics (X W : E g) : Prop := Graph D.ref X (W-p.force X)

def hamilton (X W : E g) :=
  ⟪X.2,W.1⟫_ℝ-psi D.test p.β p.l X.1 (cut (du_le_dx D.hg) X.2)

def potential (X : E g) :=
  p.l*⟪bump D.test,Shape X.1⟫_ℝ-p.ε*⟪X.2,Shape X.1⟫_ℝ -
    p.β/2*⟪X.1,outside g X.1⟫_ℝ-D.threshold/2*⟪X.1,D.mulN X.1⟫_ℝ

variable {p}

theorem Dynamics.energy (h : p.Dynamics X W) :
    p.hamilton X W = symp (W-p.force X) X/2+p.potential X := by
  have he := Spectral.energy (M := -(D.threshold • D.mulN)) (Diagonal.id _) h
  rw [neg_apply,smul_apply,inner_neg_right,real_inner_smul_right] at he
  rw [hamilton,psi,symp,real_inner_comm _ (W-p.force X).1,
    real_inner_comm _ (W-p.force X).2,potential,outside_inner]
  have ht : ⟪X.2,(W-p.force X).1⟫_ℝ = ⟪X.2,W.1⟫_ℝ + p.ε*⟪X.2,Shape X.1⟫_ℝ := by
    rw [Prod.fst_sub,force,sub_neg_eq_add,inner_add_right,real_inner_smul_right]
  linarith only [he,ht]

theorem Dynamics.left (h : p.Dynamics X W) :
    Dirichlet X.1 (X.1+p.ε • Shape X.1+W.1-inside D.hg X.2) := by
  have he := first_eq h
  simp only [ContinuousLinearMap.id_apply,Prod.fst_sub,force,sub_neg_eq_add] at he
  convert he using 1
  abel

theorem Dynamics.right (h : p.Dynamics X W) :
    Dirichlet X.2 (X.2-p.load X-W.2) := by
  have he := second_eq h
  simp only [ContinuousLinearMap.id_apply,neg_apply,smul_apply,Prod.snd_sub,force] at he
  convert he using 1
  abel

theorem symp_norm (X Y : E g) : |symp X Y| ≤ 2*‖X‖*‖Y‖ := by
  apply (abs_sub _ _).trans
  rw [two_mul,add_mul]
  exact add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (fst_le X) (snd_le Y) (norm_nonneg _) (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul (snd_le X) (fst_le Y)
      (norm_nonneg _) (norm_nonneg _)))

theorem Dynamics.diff (h : p.Dynamics X W) (k : p.Dynamics Y V) :
    p.hamilton Y V-p.hamilton X W =
      symp (W-p.force X) (Y-X) + symp (V-p.force Y-(W-p.force X)) (Y-X)/2+
        (p.potential Y-p.potential X) := by
  have he := D.ref_sym h k
  rw [symp_skew X,symp_skew Y] at he
  rw [h.energy,k.energy,sub_symp (V-p.force Y) (W-p.force X),symp_sub,symp_sub]
  linarith only [he]

theorem Valid.dynamics (h : p.Valid d a δ) {x : Spectral.Phase} (hx : PairBound (h.sheet.lift x) a) :
    p.Dynamics (h.sheet.lift x) (h.jet.vector x) := by
  unfold Dynamics
  rw [← h.agree hx]
  exact h.jet.operator _

end Datum.Params
end HeatSelection.Switch
