module

public import HeatProof.ForceCancellation

/-!
# Second order control of the pairing for bounded costate arguments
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


def standard (a : ℝ) (x : E g) := BoundedBy x.1 a ∧ BoundedBy x.2 1

theorem local_difference (ha : 0 ≤ a) (hx : standard a x) (hz : standard a z)
    (hr : PairBound (x-z) R) : ‖p.force x-p.force z-p.jac ha z (x-z)‖ ≤
    p.K a*R*‖x-z‖ := by
  rw [← p.local_eq ha hx.1 hx.2,← p.local_eq ha hz.1 hz.2]
  exact p.state.pair_error (p.costate ha) D.hg hr

theorem local_flux (ha : 0 ≤ a) (hx : standard a x) (hy : standard a y)
    (hz : standard a z) (hr : PairBound (x-z) R) (hm : PairBound (y-z) M) :
    |symp (p.force x-p.force z) (y-z)+symp (x-z) (p.force y-p.force z)| ≤
      2*p.K a*(R+M)*‖x-z‖*‖y-z‖ := by
  let J := p.jac ha z
  have hc : symp (J (x-z)) (y-z)+symp (x-z) (J (y-z)) = 0 :=
    p.jac_cancel ha hz.1 hz.2 _ _
  have he : symp (p.force x-p.force z) (y-z)+symp (x-z) (p.force y-p.force z) =
      symp (p.force x-p.force z-J (x-z)) (y-z)+
        symp (x-z) (p.force y-p.force z-J (y-z)) := by
    rw [sub_symp _ (J _) _,symp_sub _ _ (J _)]
    linarith only [hc]
  rw [he]
  apply (abs_add_le _ _).trans
  have hi := (symp_norm _ (y-z)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (p.local_difference ha hx hz hr) two_pos.le) (norm_nonneg _))
  have hj := (symp_norm (x-z) _).trans (mul_le_mul_of_nonneg_left
    (p.local_difference ha hy hz hm) (by positivity))
  apply (add_le_add hi hj).trans_eq
  ring

end Datum.Params
end HeatSelection.Switch
