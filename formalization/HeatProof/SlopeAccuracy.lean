module

public import HeatProof.MiddleTracking

/-!
# Scaled time supports for the optimal value at every sufficiently large horizon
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


theorem time_approximation (hu : BoundedBy u K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∃ X : ℝ → E g, h.Frame T X ∧ (X 0).1 = u ∧
      ∃ k : ℝ, UpperTouch (w.excess u) T k ∧ |k+h.value T X| ≤ C*P.middleError T := by
  obtain ⟨S,M,_,hb⟩ := w.model.speed_budget P.nn
  obtain ⟨C,hC,hc⟩ := h.h.transfer_factor (Real.sqrt_nonneg (3*M+1))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),h.frames,P.middle_clear w,
    P.middle_vanish.eventually_le_const one_pos] with T ht hf hm he
  obtain ⟨a,y,ho,_⟩ := w.model.optimal_exists (by linarith only [ht]) u
  obtain ⟨p,hp⟩ := hb (by linarith only [ht]) hu ho
  obtain ⟨s,hs,V,hv,hn,hh⟩ := Well.good_time hp ht
  let X := w.optPath y p
  have i := hf X (Well.budget_best hp P.nn hu)
  refine ⟨X,i,ho.1.2.2.2.1,_,hh,?_⟩
  obtain ⟨hz,hd⟩ := hm s hs
  have hx := (h.cover T X i.best.toShot s hz).2.mono (min_le_left _ _)
  have hy := i.middle hz hd
  have hj := hc hv hx hn (i.leg.inside s hz) (hy.trans he)
  rw [← i.conserve hz,neg_add_eq_sub]
  exact hj.trans (mul_le_mul_of_nonneg_left hy hC)

theorem slope_limit (hu : BoundedBy u K) (hs : -w.d < h.sigma u) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ η > 0, ∀ᶠ T in atTop, ∃ k, UpperTouch (w.excess u) T k ∧
      |k*Real.exp (h.exponent u*T)+a| < η := by
  obtain ⟨a,ha,hl⟩ := h.energy_limit hu hs
  obtain ⟨C,_,he⟩ := h.time_approximation hu
  refine ⟨a,ha,fun η hη => ?_⟩
  have hi : ∀ᶠ T in atTop, ∀ X, h.Frame T X → (X 0).1 = u →
      |a-h.scaledEnergy u T X| < η/2 := by
    apply h.on_runs hu
    intro F Z i hz _ _
    filter_upwards [Metric.tendsto_nhds.mp (hl i hz) _ (half_pos hη)] with n hn
    rwa [abs_sub_comm,← Real.dist_eq]
  have hm := (h.middle_scaled u).const_mul C
  rw [mul_zero] at hm
  filter_upwards [he,hi,hm.eventually_lt_const (half_pos hη)] with T ⟨X,i,hx,k,hk,hr⟩ ht hm
  refine ⟨k,hk,?_⟩
  have hn := mul_le_mul_of_nonneg_right hr (Real.exp_pos (h.exponent u*T)).le
  rw [← abs_of_pos (Real.exp_pos (h.exponent u*T)),← abs_mul,abs_of_pos (Real.exp_pos _),
    mul_assoc C] at hn
  have hh := ht _ i hx
  rw [scaledEnergy] at hh
  exact abs_lt.mpr ⟨by linarith only [abs_le.mp hn,abs_lt.mp hh,hm],
    by linarith only [abs_le.mp hn,abs_lt.mp hh,hm]⟩

end Prepared

end Settings

end Datum
end HeatSelection.Switch
