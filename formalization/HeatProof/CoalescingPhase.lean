module

public import HeatProof.ScaledPhase

/-!
# Bounded variations when both positions coalesce and the velocity difference vanishes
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
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {d : Decay D}
    {a δ τ θ K L M s t r q v R : ℝ} {p : Mode g}

namespace Sample
variable (u : Sample m d a δ τ θ)

variable {U : ℕ → Sample m d a δ τ θ} {σ : ℕ → ℕ}


theorem drift {c : ℝ} (hc : 0 < c) (ht : |t| ≤ M)
    (hd : ∀ r : ℝ, |r| ≤ M → ‖u.dz r-nilpotent (u.Z r)‖ ≤ c) :
    ‖u.Z t-u.Z 0‖ ≤ (2*c+c*M+|(u.Z 0).2|)*M := by
  have hm := (abs_nonneg _).trans ht
  have h₀ := abs_le.mp (show |(0:ℝ)| ≤ M by simpa using hm)
  have h₁ (r : ℝ) (hr : r ∈ Icc (-M) M) : |(u.dz r).2| ≤ c := by
    have hh := (norm_snd_le _).trans (hd r (abs_le.mpr hr))
    rwa [phase_nil,Prod.snd_sub,sub_zero,Real.norm_eq_abs] at hh
  have h₂ (r : ℝ) (hr : r ∈ Icc (-M) M) : |(u.Z r).2| ≤ c*M+|(u.Z 0).2| := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => (u.Z t).2) (f' := fun t => (u.dz t).2) (fun t _ =>
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (u.deriv t)).hasDerivWithinAt)
      (C := c) (fun t ht => h₁ t ht) (convex_Icc (-M) M) h₀ hr
    rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hh
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (hh.trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr hr) hc.le)))
  have h₃ (r : ℝ) (hr : r ∈ Icc (-M) M) : ‖u.dz r‖ ≤ 2*c+c*M+|(u.Z 0).2| := by
    have hh := (norm_le_norm_sub_add _ _).trans (add_le_add_left (hd r (abs_le.mpr hr)) _)
    rw [phase_nil,Prod.norm_def ( (u.Z r).2, (0:ℝ)),norm_zero,max_eq_left (norm_nonneg _),
      Real.norm_eq_abs] at hh
    linarith only [hh,h₂ r hr,hc]
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (u.deriv t).hasDerivWithinAt) h₃ (convex_Icc (-M) M) h₀ (abs_le.mp ht)
  rw [sub_zero,Real.norm_eq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_left ht (by positivity))

theorem mild_zero (hw : Small (fun n => (U n).w))
    (hx : Tendsto (fun n => (U n).x) atTop (𝓝 0))
    (hy : Tendsto (fun n => (U n).y) atTop (𝓝 0))
    (hv : Tendsto (fun n => ((U n).Z 0).2) atTop (𝓝 0)) : Mild U := by
  refine ⟨2,by norm_num,?_⟩
  intro B
  by_cases hb : 0 ≤ B
  · let c := 1/((3+B)*B+1)
    have hc : 0 < c := by unfold c;positivity
    have h₁ := hv.abs
    rw [abs_zero] at h₁
    filter_upwards [linear_limit hw hx hy B hc,h₁.eventually_le_const hc] with n hn hh t _ ht
    have he := (U n).drift hc ht hn
    have hz : c*((3+B)*B+1)=1 := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hz,mul_le_mul_of_nonneg_right hh hb,
      norm_le_norm_sub_add ((U n).Z t) ((U n).Z 0),(U n).Z0,hc]
  exact Eventually.of_forall fun _ t _ ht => (hb ((abs_nonneg t).trans ht)).elim

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
