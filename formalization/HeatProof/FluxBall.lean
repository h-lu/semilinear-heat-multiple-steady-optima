module

public import HeatProof.CostateScale

/-!
# Symplectic cancellation on an arbitrary bounded set of physical states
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


def lipRadius (A : ℝ) := ‖D.ref‖+(p.stretch A).L A

theorem lipRadius_nn (ha : 0 ≤ A) : 0 ≤ p.lipRadius A :=
  add_nonneg (norm_nonneg _) ((p.stretch A).L_nn ha)

theorem norm_expand (ha : 1 ≤ A) (x : E g) : ‖x‖ ≤ ‖expandState A x‖ := by
  have hp := one_pos.trans_le ha
  apply max_le_max _ le_rfl
  change ‖x.1‖ ≤ ‖A • x.1‖
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos hp]
  exact le_mul_of_one_le_left (norm_nonneg _) ha

theorem rhs_sub (x z : E g) : p.rhs x-p.rhs z = D.ref (x-z)+(p.force x-p.force z) := by
  rw [rhs,rhs,map_sub]
  abel

theorem rhs_lip (ha : 1 ≤ A) (hx : PairBound x A) (hz : PairBound z A) :
    ‖p.rhs x-p.rhs z‖ ≤ p.lipRadius A*‖x-z‖ := by
  have hp := one_pos.trans_le ha
  have he := standard_of_bound hp hx
  have hf := standard_of_bound hp hz
  have hi : ‖(p.stretch A).localForce hp.le (shrink A x)-
      (p.stretch A).localForce hp.le (shrink A z)‖ ≤ (p.stretch A).L A*‖shrink A x-shrink A z‖ :=
    (p.stretch A).state.pair_lip ((p.stretch A).costate hp.le) _ _
  rw [local_eq _ hp.le he.1 he.2,local_eq _ hp.le hf.1 hf.2,force_scale _ hp,force_scale _ hp,
    expand_sub,shrink_sub] at hi
  rw [rhs_sub,lipRadius,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (D.ref.le_opNorm _) ((norm_expand ha _).trans
    (hi.trans (mul_le_mul_of_nonneg_left (shrink_norm ha _) ((p.stretch A).L_nn hp.le)))))

theorem bounded_flux (ha : 1 ≤ A) (hn : 0 ≤ R) (ho : 0 ≤ M) (hx : PairBound x A) (hy : PairBound y A)
    (hz : PairBound z A) (hr : PairBound (x-z) R) (hm : PairBound (y-z) M) :
    |symp (p.rhs x-p.rhs z) (y-z)+symp (x-z) (p.rhs y-p.rhs z)| ≤
      2*(p.stretch A).K A*(R+M)*‖x-z‖*‖y-z‖ := by
  have hp := one_pos.trans_le ha
  have hi := (p.stretch A).local_flux hp.le (standard_of_bound hp hx) (standard_of_bound hp hy)
    (standard_of_bound hp hz) (by rw [shrink_sub]; exact shrink_bound ha hr)
      (by rw [shrink_sub]; exact shrink_bound ha hm)
  rw [force_scale _ hp,force_scale _ hp,force_scale _ hp,expand_sub,expand_sub,shrink_sub,
    shrink_sub,symp_scale hp,symp_skew (shrink _ _),symp_scale hp,← symp_skew] at hi
  rw [rhs_sub,rhs_sub,add_symp,symp_add,add_add_add_comm,ref_cancel,zero_add]
  have hk := (p.stretch A).K_nn hp.le
  exact hi.trans (mul_le_mul (mul_le_mul_of_nonneg_left (shrink_norm ha _) (by positivity))
    (shrink_norm ha _) (norm_nonneg _) (by positivity))

end Datum.Params
end HeatSelection.Switch
