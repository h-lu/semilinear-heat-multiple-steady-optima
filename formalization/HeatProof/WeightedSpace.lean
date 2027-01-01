module

public import HeatProof.PlaneControl

/-!
# Continuous pairs with a two-sided exponential weight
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


abbrev Paths (g : Geometry) := BoundedContinuousFunction ℝ (E g)

def expand (δ : ℝ) (U : Paths g) : ℝ → E g := fun t => Real.exp (δ*|t|) • U t

theorem expand_cont (δ : ℝ) (U : Paths g) : Continuous (expand δ U) :=
  (continuous_const.mul continuous_id.abs).rexp.smul U.continuous

theorem expand_bound (δ : ℝ) (U : Paths g) : ExpBound δ ‖U‖ (expand δ U) := by
  intro t
  unfold expand
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right (U.norm_coe_le_norm _) (Real.exp_pos _).le

theorem expand_sub (δ : ℝ) (U W : Paths g) : expand δ (U-W) = expand δ U-expand δ W := by
  funext t
  exact smul_sub _ _ _

theorem expand_le {U : Paths g} (h : ExpBound δ R (expand δ U)) : ‖U‖ ≤ R := by
  apply (BoundedContinuousFunction.norm_le h.nonneg).mpr
  intro t
  have ht := h t
  rw [expand,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm] at ht
  exact le_of_mul_le_mul_right ht (Real.exp_pos _)

theorem Growth.represent (hx : Growth δ X) (hc : Continuous X) : ∃ U, expand δ U = X := by
  obtain ⟨R,hR,hr⟩ := hx
  let U := fun t => Real.exp (-(δ*|t|)) • X t
  have hu : ∀ t, ‖U t‖ ≤ R := by
    intro t
    rw [show U t = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm]
    exact hr t
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup U (by unfold U;fun_prop) R hu,?_⟩
  funext t
  change Real.exp (δ*|t|) • (Real.exp (-(δ*|t|)) • X t) = X t
  rw [Real.exp_neg,smul_inv_smul₀ (Real.exp_pos _).ne']

theorem Growth.add {B : Type} [NormedAddCommGroup B] {x y : ℝ → B}
    (hx : Growth δ x) (hy : Growth δ y) : Growth δ (x+y) := by
  obtain ⟨_,_,h⟩ := hx
  obtain ⟨_,_,k⟩ := hy
  exact (h.add k).growth

theorem Growth.shift {B : Type} [NormedAddCommGroup B] {x : ℝ → B}
    (hx : Growth δ x) (hδ : 0 ≤ δ) (a : ℝ) : Growth δ (fun t => x (a+t)) := by
  obtain ⟨R,hR,hr⟩ := hx
  apply ExpBound.growth (R := R*Real.exp (δ*|a|))
  intro t
  rw [mul_assoc,← Real.exp_add,← mul_add]
  exact (hr _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le _ _) hδ)) hR)

end Spectral
end HeatSelection.Switch
