module

public import HeatProof.BendInterval

/-!
# Logarithmic part of the clock at a nonzero limiting endpoint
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


theorem clockRead_log {x : ℝ} (hc : 0 < c) (he : 0 < e) (hx : 0 < x) :
    clockRead (c*e) x+Real.log e/2 =
      Real.log (x+clockRadius (c*e) x)-Real.log c/2 := by
  have hp := mul_pos hc he
  have hr := Real.sqrt_pos.mpr hp
  have hl := clockRadius_pos hp x
  have hi : Real.sqrt (1+(x/Real.sqrt (c*e))^2) =
      clockRadius (c*e) x/Real.sqrt (c*e) := by
    rw [clockRadius,← Real.sqrt_div (by positivity),div_pow,Real.sq_sqrt hp.le,
      add_div,div_self hp.ne',add_comm]
  rw [clockRead,Real.arsinh,hi,← add_div,Real.log_div (add_pos hx hl).ne' hr.ne',
    Real.log_sqrt hp.le,Real.log_mul hc.ne' he.ne']
  ring

variable {ι : Type} {l : Filter ι} {E z : ι → ℝ} {x : ℝ}

theorem read_right (hc : 0 < c) (he : Tendsto E l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < E n)
    (hz : Tendsto z l (𝓝 x)) (hx : 0 < x) :
    Tendsto (fun n => clockRead (c*E n) (z n)+Real.log (E n)/2) l
      (𝓝 (Real.log (x+x)-Real.log c/2)) := by
  have hl := ((hz.pow 2).add (he.const_mul c)).sqrt
  rw [mul_zero,add_zero,Real.sqrt_sq hx.le] at hl
  apply (((hz.add hl).log (add_pos hx hx).ne').sub_const (Real.log c/2)).congr'
  filter_upwards [hp,hz.eventually_const_lt hx] with n hn hm
  exact (clockRead_log hc hn hm).symm

theorem read_left (hc : 0 < c) (he : Tendsto E l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < E n)
    (hz : Tendsto z l (𝓝 x)) (hx : x < 0) :
    Tendsto (fun n => clockRead (c*E n) (z n)-Real.log (E n)/2) l
      (𝓝 (-(Real.log (-x + -x)-Real.log c/2))) := by
  apply (read_right hc he hp hz.neg (neg_pos.mpr hx)).neg.congr
  intro n
  rw [clockRead_neg]
  ring

theorem bounded_read {l : Filter ι} (hz : Tendsto z l (𝓝 x)) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ n in l, |z n| ≤ B :=
  ⟨|x|+1,by positivity,hz.abs.eventually_le_const (lt_add_one _)⟩

end Datum.Bounds.Patch
end HeatSelection.Switch
