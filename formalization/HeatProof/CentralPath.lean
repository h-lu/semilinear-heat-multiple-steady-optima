module

public import HeatProof.PrimitiveGrowth

/-!
# Reconstructing the central part of the inhomogeneous heat graph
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

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}

variable {δ M K : ℝ} {u v p q : ℝ → ℝ}


def plane (D : Datum g) (q v : ℝ) : E g := q • D.axisPair + v • D.conjugate

@[simp] theorem plane_pos (D : Datum g) (q v : ℝ) : D.posCoord (plane D q v) = q := by
  simp [plane]

@[simp] theorem plane_vel (D : Datum g) (q v : ℝ) : D.velCoord (plane D q v) = v := by
  simp [plane]

theorem plane_arc (D : Datum g) (hq : Continuous q) (hv : Continuous v)
    (hu : Continuous u) (hp : Continuous p)
    (hq' : ∀ s t, q t-q s = ∫ r in s..t, v r+p r)
    (hv' : ∀ s t, v t-v s = ∫ r in s..t, u r) :
    Arc D.ref univ (fun t => plane D (q t) (v t)) (fun t => plane D (p t) (u t)) := by
  refine ⟨(show Continuous (fun t => plane D (q t) (v t)) by unfold plane; fun_prop).continuousOn,
    (show Continuous (fun t => plane D (p t) (u t)) by unfold plane; fun_prop).continuousOn,?_⟩
  intro s t _ _
  have hh := (D.axis_graph.smul (∫ r in s..t, q r)).add
    (D.conjugate_graph.smul (∫ r in s..t, v r))
  rw [smul_zero,zero_add] at hh
  have he := hq' s t
  rw [intervalIntegral.integral_add (hv.intervalIntegrable _ _) (hp.intervalIntegrable _ _)] at he
  unfold plane
  rw [intervalIntegral.integral_add ((show Continuous (fun r => q r • D.axisPair) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun r => v r • D.conjugate) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_add ((show Continuous (fun r => p r • D.axisPair) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun r => u r • D.conjugate) by fun_prop).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_smul_const]
  rw [add_sub_add_comm,← sub_smul,← sub_smul,hv' s t,he,add_smul]
  convert hh using 1
  abel

theorem plane_bound (D : Datum g) (hq : ExpBound δ M q) (hv : ExpBound δ R v) :
    ExpBound δ (‖D.axisPair‖*M+‖D.conjugate‖*R) (fun t => plane D (q t) (v t)) := by
  intro t
  unfold plane
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,add_mul,mul_assoc,mul_assoc ‖D.conjugate‖,mul_comm _ ‖D.axisPair‖,
    mul_comm _ ‖D.conjugate‖]
  exact add_le_add (mul_le_mul_of_nonneg_left (hq _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hv _) (norm_nonneg _))

end Spectral
end HeatSelection.Switch
