module

public import HeatProof.ScreenResolvent

/-!
# Convergence to the identity and the exact Laplacian on its domain
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Picone
variable {f h x y A P : H g} {t : ℝ} {hg : Allowed g} {ht : 0 < t}


theorem J_dist (hg : Allowed g) (ht : 0 < t) (x y : H g) :
    dist (J hg ht x) (J hg ht y) ≤ dist x y := by
  simpa only [J,NNReal.coe_one,one_mul] using (resolve_lipschitz (pure_model hg) ht).dist_le_mul x y

def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem step_pos (n : ℕ) : 0 < step n := by unfold step;positivity
theorem step_zero : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem J_limit (hg : Allowed g) (x : H g) :
    Tendsto (fun n => J hg (step_pos n) x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨y,⟨f,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (poisson_dense hg x) (δ/3) (by positivity)
  have hm := step_zero.mul_const ‖f‖
  rw [zero_mul] at hm
  filter_upwards [hm.eventually (gt_mem_nhds (by positivity : 0 < δ/3))] with n hn
  let y := poisson hg f
  let z := y + step n • f
  have he : J hg (step_pos n) z = y :=
    resolve_eq (pure_model hg) (step_pos n) (link.mpr (poisson_spec hg f))
  have h₁ := J_dist hg (step_pos n) x z
  rw [he] at h₁
  have hz : dist y z = step n * ‖f‖ := by
    rw [dist_comm,dist_eq_norm]
    dsimp only [z]
    rw [add_sub_cancel_left,norm_smul_of_nonneg (step_pos n).le]
  refine (dist_triangle _ y _).trans_lt ?_
  rw [dist_comm y x]
  change dist x y < _ at hy
  linarith only [h₁,hz,hy,hn,dist_triangle x y z]

theorem J_derivative (hg : Allowed g) (ht : 0 < t) (hd : Dirichlet x (-f)) :
    t⁻¹ • (x - J hg ht x) = J hg ht f := by
  have he : J hg ht (x+t • f) = x := resolve_eq (pure_model hg) ht (link.mpr hd)
  have hi := J_sub hg ht (x+t • f) x
  rw [add_sub_cancel_left,J_smul,he] at hi
  rw [← hi,inv_smul_smul₀ ht.ne']

end Picone
end HeatSelection.Switch
