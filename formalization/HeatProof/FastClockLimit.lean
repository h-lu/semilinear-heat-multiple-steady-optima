module

public import HeatProof.FastDirection

/-!
# The fast initial reading has a limit common to all optimal horizons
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


def limitRatio (x : Spectral.Phase) := h.h.quadratic false x/h.h.normalization false

theorem Departure.read_eq {h : P.Prepared w} (hd : h.Departure false x) (hc : 0 < c) :
    clockRead (c*h.h.energy x) x.1 = clockRead (c*h.energyRatio x) (ray x).1 := by
  have hp := hd.positive
  have he := Real.sqrt_pos.mpr (mul_pos hc hd.crossing)
  rw [clockRead,clockRead,energyRatio,← mul_div_assoc,Real.sqrt_div (mul_pos hc hd.crossing).le,
    Real.sqrt_sq hp.le,show (ray x).1 = x.2⁻¹*x.1 from rfl]
  congr 1
  field_simp

namespace Runs
variable {h} {F : ℕ → ℝ} {Z : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem energy_ratio (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u = 0) (hd : h.Direction u x) :
    Tendsto (fun n => h.energyRatio (h.left (F n) (Z n))) atTop (𝓝 (h.limitRatio x)) := by
  have hx := hd i hu
  have hm := ((i.vanish hu hs).norm.const_mul
    (h.h.normalization false*h.h.formError)).mul (hx.norm.pow 2)
  rw [norm_zero,mul_zero,zero_mul] at hm
  let z := fun n => h.left (F n) (Z n)
  have hl : Tendsto (fun n => h.h.quadratic false (ray (z n))-
      h.h.normalization false*h.energyRatio (z n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
      (Eventually.of_forall (fun _ => norm_nonneg _))
    filter_upwards [i.launch (b := false) hu hs] with n hn
    exact hn.expansion (i.frame n).left_inside
  have hc : Continuous (h.h.quadratic false) := by unfold quadratic;fun_prop
  have ht := ((hc.continuousAt.tendsto.comp hx).sub hl).div_const (h.h.normalization false)
  rw [sub_zero] at ht
  apply ht.congr
  intro n
  rw [Function.comp_apply,sub_sub_cancel,mul_div_cancel_left₀ _ (h.flat.norm_pos false).ne']

theorem read_limit (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u = 0) (hd : h.Direction u x)
    (hc : 0 < c) : Tendsto (fun n => clockRead (c*h.value (F n) (Z n)) (h.left (F n) (Z n)).1)
      atTop (𝓝 (clockRead (c*h.limitRatio x) x.1)) := by
  have hl := i.energy_ratio hu hs hd
  have hp : 0 < h.limitRatio x := by
    apply (div_pos D.inertia_pos (by norm_num : (0:ℝ) < 8)).trans_le
    apply ge_of_tendsto hl
    filter_upwards [i.launch (b := false) hu hs] with n hn
    exact hn.ratio
  apply ((hd i hu).fst_nhds.div (hl.const_mul c).sqrt
    (Real.sqrt_pos.mpr (mul_pos hc hp)).ne').arsinh.congr'
  filter_upwards [i.launch (b := false) hu hs] with n hn
  exact (hn.read_eq hc).symm

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
