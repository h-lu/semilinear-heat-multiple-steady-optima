module

public import HeatProof.HalfComparison

/-!
# Exponential time profiles for the two heat equations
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
namespace Datum
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}

variable {S I : Set ℝ} {Y R f j u v : Path g} {p : Mode g}


def pulse (k d a t : ℝ) := d*Real.exp (k*(t-a))

def run (k d a : ℝ) (x : H g) (t : ℝ) := pulse k d a t • x

@[simp] theorem pulse_start : pulse k d a a = d := by simp [pulse]
@[simp] theorem run_start : run k d a x a = d • x := by rw [run,pulse_start]

theorem pulse_pos (k a t : ℝ) (hd : 0 < d) : 0 < pulse k d a t :=
  mul_pos hd (Real.exp_pos _)

theorem pulse_le (hd : 0 ≤ d) (ht : k*(t-a) ≤ 0) : pulse k d a t ≤ d :=
  mul_le_of_le_one_right hd (Real.exp_le_one_iff.mpr ht)

theorem pulse_past (hk : 0 < k) (d a : ℝ) : Tendsto (pulse k d a) atBot (𝓝 0) := by
  have ht : Tendsto (fun t => t-a) atBot atBot :=
    tendsto_atBot.2 fun r => (eventually_le_atBot (r+a)).mono fun _ h => sub_le_iff_le_add.mpr h
  unfold pulse
  simpa only [Function.comp_def,mul_zero] using
    (Real.tendsto_exp_atBot.comp (ht.const_mul_atBot hk)).const_mul d

theorem pulse_future (hk : k < 0) (d a : ℝ) : Tendsto (pulse k d a) atTop (𝓝 0) := by
  have ht : Tendsto (fun t => t-a) atTop atTop :=
    tendsto_atTop.2 fun r => (eventually_ge_atTop (r+a)).mono fun _ h => le_sub_iff_add_le.mpr h
  unfold pulse
  simpa only [Function.comp_def,mul_zero] using
    (Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg hk)).const_mul d

theorem profile_forward (h : Dirichlet x (x+k • x-y)) (d a : ℝ) :
    Forward S (run k d a x) (run k d a y) := by
  intro s t _ ht
  have hh := h.smul (pulse k d a s)
  rw [smul_sub,smul_add,smul_comm _ k] at hh
  have he (z : H g) : offset s (run k d a z) =
      fun r => Real.exp (k*r) • run k d a z s := by
    funext r
    rw [offset,run,run,pulse,pulse,show k*(s+r-a) = k*r+k*(s-a) by ring,Real.exp_add,
      ← mul_smul (Real.exp _),mul_left_comm]
  rw [he,he]
  exact driven (sub_nonneg.mpr ht) hh

theorem profile_reverse (h : Dirichlet x (x+(-k) • x-y)) (d a : ℝ) :
    Reverse S (run k d a x) (run k d a y) := by
  intro s t _ ht
  have hh := h.smul (pulse k d a t)
  rw [smul_sub,smul_add,smul_comm _ (-k)] at hh
  have he (z : H g) : backwards t (run k d a z) =
      fun r => Real.exp (-k*r) • run k d a z t := by
    funext r
    rw [backwards,run,run,pulse,pulse,show k*(t-r-a) = -k*r+k*(t-a) by ring,Real.exp_add,
      ← mul_smul (Real.exp _),mul_left_comm]
  rw [he,he]
  exact driven (sub_nonneg.mpr ht) hh

end Datum
end HeatSelection.Switch
