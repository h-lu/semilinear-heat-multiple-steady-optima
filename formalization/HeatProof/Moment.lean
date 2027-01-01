module

public import HeatProof.Plancherel

/-!
# Real coordinates for time Fourier transforms on finite intervals
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {s T ν : ℝ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ ψ : ℝ → ℝ} {u v y : ℝ → E}

def cw (ν t : ℝ) := Real.cos (ν*t)
def sw (ν t : ℝ) := -Real.sin (ν*t)

theorem cw_cont (ν : ℝ) : Continuous (cw ν) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)
theorem sw_cont (ν : ℝ) : Continuous (sw ν) :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg

def moment (s T : ℝ) (φ : ℝ → ℝ) (u : ℝ → E) := ∫ t, φ t • u t ∂dt s T

theorem time_smul (hφ : Continuous φ) (hu : MemLp u 2 (dt s T)) :
    MemLp (fun t => φ t • u t) 2 (dt s T) :=
  (dt_memLp hφ.continuousOn ∞).smul hu

theorem moment_int (hφ : Continuous φ) (hu : MemLp u 2 (dt s T)) :
    Integrable (fun t => φ t • u t) (dt s T) :=
  (time_smul hφ hu).integrable (by norm_num)

theorem moment_sub (hφ : Continuous φ) (hu : MemLp u 2 (dt s T)) (hv : MemLp v 2 (dt s T)) :
    moment s T φ (fun t => u t - v t) = moment s T φ u - moment s T φ v := by
  simp only [moment,smul_sub,integral_sub (moment_int hφ hu) (moment_int hφ hv)]

theorem moment_add (hφ : Continuous φ) (hu : MemLp u 2 (dt s T)) (hv : MemLp v 2 (dt s T)) :
    moment s T φ (fun t => u t + v t) = moment s T φ u + moment s T φ v := by
  simp only [moment,smul_add,integral_add (moment_int hφ hu) (moment_int hφ hv)]

theorem moment_smul (c : ℝ) :
    moment s T φ (fun t => c • u t) = c • moment s T φ u := by
  simp only [moment,smul_comm _ c,integral_smul]

theorem moment_clm [CompleteSpace E] [CompleteSpace F] (hφ : Continuous φ) (hu : MemLp u 2 (dt s T)) (L : E →L[ℝ] F) :
    moment s T φ (fun t => L (u t)) = L (moment s T φ u) := by
  rw [moment,moment,← L.integral_comp_comm (moment_int hφ hu)]
  simp only [map_smul]

theorem moment_congr (φ : ℝ → ℝ) (he : u =ᵐ[dt s T] v) :
    moment s T φ u = moment s T φ v :=
  integral_congr_ae (he.mono fun t h => by dsimp;rw [h])

end HeatSelection
