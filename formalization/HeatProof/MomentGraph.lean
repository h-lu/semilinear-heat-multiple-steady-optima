module

public import HeatProof.TimeProduct

/-!
# Fourier transform of the forward and backward Dirichlet equations
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {s T ν : ℝ} {φ ψ : ℝ → ℝ} {y v h : Path g}

theorem moment_deriv (hy : Derivatives s T y v h) (ht : s ≤ T)
    (hs : y s = 0) (hT : y T = 0) (hc : Continuous ψ) (c : ℝ)
    (hd : ∀ t, HasDerivAt φ (c*ψ t) t) :
    moment s T φ v = -c • moment s T ψ y := by
  have hf := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h₀ := hy.product_integral ht (continuous_const.mul hc) hd
  rw [integral_add (moment_int (continuous_const.mul hc) (dt_memLp (hy.primitive.continuous ht) 2))
    (moment_int hf hy.1),hs,hT,smul_zero,smul_zero,sub_zero] at h₀
  change (∫ t, (c*ψ t) • y t ∂dt s T) + moment s T φ v = 0 at h₀
  simp only [mul_smul,integral_smul] at h₀
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right h₀

theorem moment_velocity (hy : Derivatives s T y v h) (ht : s ≤ T)
    (hs : y s = 0) (hT : y T = 0) (ν : ℝ) :
    moment s T (cw ν) v = -ν • moment s T (sw ν) y ∧
    moment s T (sw ν) v = ν • moment s T (cw ν) y := by
  constructor
  · refine moment_deriv hy ht hs hT (sw_cont ν) ν ?_
    intro t
    simpa only [mul_one,cw,sw,mul_comm ν (-Real.sin _)] using!
      ((hasDerivAt_id' t).const_mul ν).cos
  have hd : ∀ t, HasDerivAt (sw ν) (-ν*cw ν t) t := by
    intro t
    simpa only [mul_one,sw,cw,mul_comm (Real.cos _) ν,neg_mul] using!
      ((hasDerivAt_id' t).const_mul ν).sin.neg
  simpa only [neg_neg] using moment_deriv hy ht hs hT (cw_cont ν) (-ν) hd

variable {P : Problem g} {a p : H g} {D : Linearized P a p}

theorem moment_eq (hy : Derivatives s T y v h) (ht : s ≤ T) (hc : Continuous φ)
    (d : ℝ) (F : Path g) (he : ∀ᵐ t ∂dt s T, F t = d • v t - h t + D.Q (y t)) :
    moment s T φ F = d • moment s T φ v - moment s T φ h + D.Q (moment s T φ y) := by
  have hm := dt_memLp (hy.primitive.continuous ht) 2
  have hv : MemLp (fun t => d • v t) 2 (dt s T) := hy.1.const_smul d
  have hu : MemLp (fun t => d • v t - h t) 2 (dt s T) := hv.sub hy.2.1
  have hq : MemLp (fun t => D.Q (y t)) 2 (dt s T) := D.Q.comp_memLp' hm
  rw [moment_congr φ (show F =ᵐ[dt s T] fun t => d • v t - h t + D.Q (y t) from he),
    moment_add hc hu hq,moment_sub hc hv hy.2.1,moment_clm hc hm,moment_smul]

theorem transform_graph (hy : Derivatives s T y v h) (hg : Allowed g) (ht : s ≤ T)
    (hs : y s = 0) (hT : y T = 0) (ν d : ℝ) (F : Path g)
    (he : ∀ᵐ t ∂dt s T, F t = d • v t - h t + D.Q (y t)) :
    Harmonic D (d*ν) (moment s T (cw ν) F) (moment s T (sw ν) F)
      (moment s T (cw ν) y) (moment s T (sw ν) y) := by
  obtain ⟨hv,hw⟩ := moment_velocity hy ht hs hT ν
  rw [moment_eq hy ht (cw_cont _) d F he,moment_eq hy ht (sw_cont _) d F he,
    hv,hw,neg_smul,smul_neg,smul_smul,smul_smul]
  exact ⟨by convert hy.moment hg (cw_cont ν) using 1;abel,
    by convert hy.moment hg (sw_cont ν) using 1;abel⟩

end HeatSelection
