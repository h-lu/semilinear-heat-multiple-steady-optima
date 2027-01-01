module

public import HeatProof.WeightOutput

/-!
# The cubic spatial gain versus the quadratic cost of the time cutoff
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace Carleman
variable {α τ s T c M L : ℝ} {y v h : Path g} {hg : Allowed g}
variable {χ d : ℝ → ℝ} {B : ℝ}

theorem massN_upper (hg : Allowed g) (hα : 0 < α)
    (hb : ∀ τ : ℝ, ∀ᵐ ξ ∂dx g, ξ ∉ actuator g → c*τ^2-M ≤ coeffV α τ ξ)
    (hy : Derivatives s T y v h) (ht : s ≤ T)
    (hz : ∀ᵐ t ∂dt s T, cut (du_le_dx hg) (y t) = 0)
    (hv : ∀ᵐ t ∂dt s T, ∀ᵐ ξ ∂dx g, |(v t-h t) ξ| ≤ L * |y t ξ|)
    (hd : ∀ t, HasDerivAt χ (d t) t) (hc : Continuous d)
    (hs : χ s = 0) (ht' : χ T = 0) (hB : ∀ t ∈ Icc s T, |d t| ≤ B)
    (n : ℕ) :
    let τ : ℝ := ↑(n+1:ℕ)
    τ*(c*τ^2-M)*massN α χ y s T (n+1) ≤
      (4*(τ^2*(B^2*‖W g α 1‖^2)))*massN α χ y s T n +
        τ^2*(4*L^2+18*‖K g α‖^2)*massN α χ y s T (n+1) := by
  intro τ
  have hτ : 1 ≤ τ := by unfold τ;norm_cast;omega
  have hχ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let w (t : ℝ) := χ t ^ (n+1)
  let w' (t : ℝ) := τ * χ t ^ n * d t
  have hd' (t : ℝ) : HasDerivAt w (w' t) t := by
    simpa only [Nat.add_sub_cancel] using! (hd t).pow (n+1)
  have hc' : Continuous w' := (continuous_const.mul (hχ.pow n)).mul hc
  have hy' := hy.mul ht hc' hd'
  have hh := space_time hg hα (zero_le_one.trans hτ) (hb τ) hy' ht
    (by simp [w,hs]) (by simp [w,ht']) (hz.mono fun t h => by rw [map_smul,h,smul_zero])
  have hp (t : ℝ) : W g α τ (w t • y t) = power α χ y (n+1) t := map_smul _ _ _
  simp only [hp] at hh
  let J := 4*(τ^2*(B^2*‖W g α 1‖^2))
  let I := τ^2*(4*L^2+18*‖K g α‖^2)
  have hi := power_int α hχ (hy.primitive.continuous ht)
  have ho := norm_sq_integrable (output_mem hy' ht α τ)
  simp only [hp] at ho
  refine hh.trans ?_
  unfold massN
  rw [← integral_const_mul,← integral_const_mul,← integral_add ( (hi n).const_mul J)
    ((hi (n+1)).const_mul I)]
  refine integral_mono_ae ho (((hi n).const_mul J).add ((hi (n+1)).const_mul I)) ?_
  filter_upwards [hv,dt_ae_closed s T] with t h' hr
  have h₁ := cut_cost (α := α) (d := w' t) (c := w t) hτ h'
  rw [hp] at h₁
  refine h₁.trans (add_le_add_left ?_ _)
  have he := lower_power (χ := χ) α t n y (hB t hr)
  unfold J
  rw [mul_assoc (4:ℝ)]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

end Carleman
end HeatSelection
