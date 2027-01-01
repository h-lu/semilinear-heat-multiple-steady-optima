module

public import HeatProof.Composition

/-!
# Monotone smooth approximation without a growth hypothesis

Interpolate successive sampled values by a flat smooth transition in
each interval. The mesh and the truncation radius are independent of
any spatial or time discretization.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection



namespace Interpolation

variable {f : ℝ → ℝ} {a h x : ℝ} {n : ℕ}

def grid (f : ℝ → ℝ) (a h : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => f a
  | n+1 => fun x => grid f a h n x + (f (a + (n+1:ℕ)*h) - f (a + n*h)) *
      Real.smoothTransition ((x-(a+n*h))/h)

theorem smooth (f : ℝ → ℝ) (a h : ℝ) (n : ℕ) : ContDiff ℝ ∞ (grid f a h n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    exact ih.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const h)))

theorem next_eq (a h : ℝ) (n : ℕ) : a + (n+1:ℕ)*h = a + n*h + h := by push_cast;ring

theorem mono (hf : Monotone f) (hh : 0 < h) (n : ℕ) : Monotone (grid f a h n) := by
  induction n with
  | zero => exact monotone_const
  | succ n ih =>
    refine ih.add (Monotone.const_mul ?_ (sub_nonneg.mpr (hf (by
      rw [next_eq]; exact le_add_of_nonneg_right hh.le))))
    intro x y hxy
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hh.le)

theorem prev_eq (hh : 0 < h) (hx : x ≤ a+n*h) :
    grid f a h (n+1) x = grid f a h n x := by
  simp only [grid,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hh.le),mul_zero,add_zero]

theorem left (hh : 0 < h) (hx : x ≤ a) (n : ℕ) : grid f a h n x = f a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prev_eq hh (hx.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hh.le))),ih]

theorem right (hh : 0 < h) (hx : a+n*h ≤ x) : grid f a h n x = f (a+n*h) := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    rw [next_eq] at hx
    have he : 1 ≤ (x-(a+n*h))/h := (le_div_iff₀ hh).mpr (by linarith only [hx])
    simp only [grid,Real.smoothTransition.one_of_one_le he,ih (by linarith),mul_one]
    ring

theorem bounds (hf : Monotone f) (hh : 0 < h) (hx : x ∈ Icc a (a+n*h)) :
    f (x-h) ≤ grid f a h n x ∧ grid f a h n x ≤ f (x+h) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,mem_Icc] at hx
    rw [grid]
    exact ⟨hf (by linarith),hf (by linarith)⟩
  | succ n ih =>
    rw [next_eq] at hx
    by_cases hle : x ≤ a+n*h
    · rw [prev_eq hh hle]
      exact ih ⟨hx.1,hle⟩
    · have hlo : a+n*h ≤ x := (lt_of_not_ge hle).le
      have hl : grid f a h (n+1) (a+n*h) = f (a+n*h) := by
        rw [prev_eq hh le_rfl,right hh le_rfl]
      have hr := right (f := f) (n := n+1) (a := a) hh (le_refl _)
      have hmon := mono (a := a) hf hh (n+1)
      rw [next_eq] at hr
      exact ⟨(hf (show x-h ≤ a+n*h by linarith only [hx.2])).trans
          (hl.ge.trans (hmon hlo)),
        (hmon hx.2).trans (hr.le.trans (hf (add_le_add_left hlo h)))⟩

theorem globally_lipschitz (f : ℝ → ℝ) (a : ℝ) (hh : 0 < h) (n : ℕ) :
    ∃ K, LipschitzWith K (grid f a h n) := by
  have hs := smooth f a h n
  have hc := hs.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := a+n*h)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨⟨max 0 C,le_max_left _ _⟩,lipschitzWith_of_nnNorm_deriv_le
    (hs.differentiable (by simp)) (fun x => ?_)⟩
  change ‖deriv (grid f a h n) x‖ ≤ max 0 C
  rcases lt_or_ge x a with hx|hx
  · have he : grid f a h n =ᶠ[𝓝 x] fun _ => f a := by
      filter_upwards [gt_mem_nhds hx] with y hy using left hh hy.le n
    rw [he.deriv_eq,deriv_const,norm_zero]
    exact le_max_left _ _
  rcases lt_or_ge (a+n*h) x with hy|hy
  · have he : grid f a h n =ᶠ[𝓝 x] fun _ => f (a+n*h) := by
      filter_upwards [lt_mem_nhds hy] with y hy using right hh hy.le
    rw [he.deriv_eq,deriv_const,norm_zero]
    exact le_max_left _ _
  exact (hC x ⟨hx,hy⟩).trans (le_max_right _ _)

end Interpolation
end HeatSelection
