module

public import HeatProof.AbsorbRemote

/-!
# Decay of the relative error even after growth through the full flight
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
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}

namespace Prepared
variable {P} (h : P.Prepared w)


theorem attenuation_lim (P : Settings D K) (w : D.Well) (hs : s ≤ 10*P.δ) :
    Tendsto (fun T => attenuation P w T*Real.exp (s*P.span w T)) atTop (𝓝 0) := by
  have hd : 0 < (P.τ-P.θ)-P.δ-s := by linarith only [P.fast,P.slow,P.dpos,hs]
  have ht := (P.span_lim w).const_mul_atTop hd
  have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul
    (diffFactor P.d P.δ P.a P.τ w P.b*spread P)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [(P.span_lim w).eventually (eventually_ge_atTop 0)] with t ht
  simp only [attenuation,farScale,abs_of_nonneg ht,Function.comp_apply,mul_assoc,← Real.exp_add]
  ring_nf
  rw [mul_assoc _ (Real.exp _) _,← Real.exp_add]
  ring_nf

theorem attenuation_zero (P : Settings D K) (w : D.Well) :
    Tendsto (fun T => |attenuation P w T|) atTop (𝓝 0) := by
  simpa using (attenuation_lim P w (show 0 ≤ 10*P.δ by have := P.dpos;positivity)).abs

theorem fraction_lim : Tendsto h.fraction atTop (𝓝 0) := by
  unfold fraction
  simpa only [zero_mul,mul_zero] using
    ((attenuation_zero P w).const_mul 2).mul_const h.amplification

theorem fraction_tiny (hc : 0 < c) :
    ∀ᶠ T in atTop, ∀ X, h.Frame T X → ∀ b : Bool,
      h.fraction T ≤ c*‖h.left T X-(w.location b,0)‖ := by
  have hh := ((attenuation_lim P w (show 2*P.δ ≤ 10*P.δ by linarith only [P.dpos])).abs.mul_const
    (2*h.amplification*P.flightFactor))
  rw [abs_zero,zero_mul] at hh
  filter_upwards [hh.eventually_le_const (mul_pos hc P.opos)] with T ht X i b
  rw [abs_mul,abs_of_pos (Real.exp_pos _),show 2*P.δ*P.span w T=P.δ*(P.finish w T-P.L)
    by unfold span;ring] at ht
  apply le_of_mul_le_mul_right _ P.opos
  have he := mul_le_mul_of_nonneg_right ht (norm_nonneg (h.left T X-(w.location b,0)))
  have hf := mul_le_mul_of_nonneg_left (i.transit_bound b) (h.fraction_nn T)
  unfold fraction at *
  linarith only [he,hf]

end Prepared

end Settings

end Datum
end HeatSelection.Switch
