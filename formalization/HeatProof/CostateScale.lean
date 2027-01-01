module

public import HeatProof.SmallCostate

/-!
# Rescaling the costate when applying the local estimates on a bounded ball
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum.Params
variable {D : Datum g} (p : Params D) {S I : Set ℝ} {X Z : ℝ → E g} {x y : E g} {s t T K : ℝ}

open Local
variable {A R M a b c r : ℝ} {z v u : E g} {Y : ℝ → E g}


def shrink (A : ℝ) (x : E g) : E g := (x.1,A⁻¹ • x.2)
def expandState (A : ℝ) (x : E g) : E g := (A • x.1,x.2)
def stretch (A : ℝ) : Params D := ⟨A*p.ε,p.β,p.l⟩

theorem shrink_sub (A : ℝ) (x z : E g) : shrink A x-shrink A z = shrink A (x-z) :=
  Prod.ext rfl (smul_sub _ _ _).symm

theorem expand_sub (A : ℝ) (x z : E g) :
    expandState A x-expandState A z = expandState A (x-z) :=
  Prod.ext (smul_sub _ _ _).symm rfl

theorem shrink_norm (ha : 1 ≤ A) (x : E g) : ‖shrink A x‖ ≤ ‖x‖ := by
  have hp := one_pos.trans_le ha
  exact max_le (norm_fst_le x) (by
    change ‖A⁻¹ • x.2‖ ≤ ‖x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ha)).trans (norm_snd_le x))

theorem shrink_bound (ha : 1 ≤ A) (hx : PairBound x R) : PairBound (shrink A x) R := by
  have hp := one_pos.trans_le ha
  refine ⟨hx.1,?_⟩
  change BoundedBy (A⁻¹ • x.2) R
  filter_upwards [hx.2,Lp.coeFn_smul A⁻¹ x.2] with ξ hξ he
  rw [he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ ha)).trans hξ

theorem standard_of_bound (ha : 0 < A) (hx : PairBound x A) : standard A (shrink A x) := by
  refine ⟨hx.1,?_⟩
  change BoundedBy (A⁻¹ • x.2) 1
  filter_upwards [hx.2,Lp.coeFn_smul A⁻¹ x.2] with ξ hξ he
  rw [he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ha)]
  exact (mul_le_mul_of_nonneg_left hξ (inv_pos.mpr ha).le).trans_eq (inv_mul_cancel₀ ha.ne')

theorem symp_scale (ha : 0 < A) (x y : E g) :
    symp (expandState A x) (shrink A y) = symp x y := by
  rw [symp,expandState,shrink,symp]
  simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]

theorem force_scale (ha : 0 < A) (x : E g) :
    (p.stretch A).force (shrink A x) = expandState A (p.force x) := by
  simp only [stretch,force,load,shrink,expandState,map_smul,smul_neg,mul_smul,
    smul_comm p.ε A⁻¹,smul_inv_smul₀ ha.ne']

end Datum.Params
end HeatSelection.Switch
