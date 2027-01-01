module

public import HeatProof.Cutoff

/-!
# Trace by interior approximation in the exact graph norm
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {φ ψ : Space g → ℝ} {f : ℕ → Space g → ℝ}

/-- The errors created by differentiating the radial cutoff are small in L².
Both the value and the gradient limits use this statement. -/
theorem boundary_limit (hg : Allowed g) (hf : ∀ k, Continuous (f k))
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (he : ∀ k x, f k x = inside g k x * φ x + slope g k x * wall g x * ψ x) :
    Tendsto (fun k => field (f k) (hf k)) atTop (𝓝 (field φ hφ)) := by
  obtain ⟨C,hC,hb⟩ := slope_wall_bound hg
  let B := fun x => (|φ x| + C * |ψ x|) ^ 2
  have hB : Continuous B := by unfold B; fun_prop
  have hint := (continuous_mem_dx hB 1).integrable (by norm_num)
  have hl : Tendsto (fun k => ∫ x, (f k x - φ x) ^ 2 ∂dx g) atTop (𝓝 0) := by
    rw [← integral_zero (μ := dx g) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence B
      (fun k => ((hf k |>.sub hφ).pow 2).aestronglyMeasurable) hint (fun k => ?_) ?_
    · filter_upwards [dx_ae g] with x hx
      have h1 := inside_bounds g k x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _), ← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [he,show inside g k x * φ x + slope g k x * wall g x * ψ x - φ x =
        (inside g k x - 1) * φ x + slope g k x * wall g x * ψ x by ring]
      apply le_trans (abs_add_le _ _)
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by
        rw [abs_of_nonpos (sub_nonpos.mpr h1.2)]; linarith only [h1.1]))
        (mul_le_mul_of_nonneg_right (hb k x hx) (abs_nonneg _))
    · filter_upwards [dx_ae g] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [inside_eventually hg hx] with k hk
      simp [he,hk.1,hk.2]
  have he' (k : ℕ) : ‖field (f k) (hf k) - field φ hφ‖ ^ 2 =
      ∫ x, (f k x - φ x) ^ 2 ∂dx g := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [field_ae (hf := hf k),field_ae (hf := hφ),
      Lp.coeFn_sub (field (f k) (hf k)) (field φ hφ)] with x h1 h2 h3
    rw [h3,Pi.sub_apply,h1,h2,Real.inner_apply,sq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [← he',Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hl.sqrt

theorem inside_limit (hg : Allowed g) (hφ : Continuous φ) :
    Tendsto (fun k => field (inside g k * φ) ((inside_test hg k).1.continuous.mul hφ))
      atTop (𝓝 (field φ hφ)) :=
  boundary_limit hg _ hφ (continuous_const (y := (0 : ℝ))) (by simp)

theorem slope_limit (hg : Allowed g) (hφ : Continuous φ) :
    Tendsto (fun k => field (slope g k * wall g * φ)
      (((slope_continuous g k).mul (wall_smooth g).continuous).mul hφ))
      atTop (𝓝 (0:H g)) := by
  rw [← field_zero]
  exact boundary_limit (φ := 0) hg _ continuous_const hφ (by simp)

theorem wall_trace (hg : Allowed g) (hφ : ContDiff ℝ ∞ φ) :
    ZeroTrace (field (wall g * φ) ((wall_smooth g).mul hφ).continuous)
      (fun i => field (partialAt i (wall g * φ))
        (smooth_partial ((wall_smooth g).mul hφ) i).continuous) := by
  let w := wall g * φ
  have hw : ContDiff ℝ ∞ w := (wall_smooth g).mul hφ
  have htest (k : ℕ) : Test (domain g) (inside g k * w) := (inside_test hg k).mul hw
  refine ⟨fun i => weakD_smooth hw i, fun k => inside g k * w,htest,
    (field_limit _).mp (inside_limit hg hw.continuous),fun i => ?_⟩
  refine (field_limit fun k => (smooth_partial (htest k).1 i).continuous).mp ?_
  have hc : Continuous (fun x => (-2 * coord i x) * φ x) :=
    (continuous_const.mul (coord_smooth i).continuous).mul hφ.continuous
  apply boundary_limit hg _ (smooth_partial hw i).continuous hc
  intro k x
  rw [partial_mul (inside_test hg k).1 hw,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,partial_inside]
  simp only [w, Pi.mul_apply]
  ring

end HeatSelection
