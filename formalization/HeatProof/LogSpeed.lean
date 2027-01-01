module

public import HeatProof.BendSpeed

/-!
# Uniform relative error when time is measured by an inverse hyperbolic sine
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
namespace Datum.Bounds.Patch
variable {a b s t r u v k c e A B C L M R : ℝ} {f f' j j' : ℝ → ℝ}


theorem ratio_error {N P : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ N)
    (hp : 0 < P) (hr : 0 < r) (hv : 0 < v) (hx : N ≤ k*v) (hy : N ≤ M*P)
    (he : |v^2-r^2*P^2| ≤ c*N^3) :
    |v/P-r| ≤ c*k^2*M*v := by
  have hm := pow_le_pow_left₀ hn hx 2
  have hl := mul_le_mul_of_nonneg_left (mul_le_mul hm hy hn (sq_nonneg _)) hc
  have hh := mul_le_mul_of_nonneg_left (show v ≤ v+r*P from le_add_of_nonneg_right (mul_pos hr hp).le)
    (by have : 0 ≤ M := nonneg_of_mul_nonneg_left (hn.trans hy) hp;positivity :
      0 ≤ c*k^2*M*v*P)
  rw [div_sub' hp.ne',mul_comm P r,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ (add_pos hv (mul_pos hr hp))
  have hz : |v-r*P| * (v+r*P) = |v^2-r^2*P^2| := by
    rw [← abs_of_pos (add_pos hv (mul_pos hr hp)),← abs_mul]
    congr 1
    ring
  rw [hz]
  apply he.trans
  linarith only [hl,hh]

theorem small_cubic {N P : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ N)
    (hp : 0 < P) (hr : 0 < r) (hx : N ≤ k*v)
    (ht : N ≤ A) (ha : c*k^2*A ≤ 1/2) (he : |v^2-r^2*P^2| ≤ c*N^3) :
    v ≤ 2*r*P := by
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hn hx 2) ht hn
    (sq_nonneg _)) hc
  have hl := mul_le_mul_of_nonneg_right ha (sq_nonneg v)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hm,hl,(abs_le.mp he).2,sq_nonneg v]

end Datum.Bounds.Patch
end HeatSelection.Switch
