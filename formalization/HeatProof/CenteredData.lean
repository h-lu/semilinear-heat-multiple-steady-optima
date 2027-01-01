module

public import HeatProof.ThresholdEndpoints

/-!
# Mean decomposition with the spatial measure of the original ball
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


def enlarged (K₀ : ℝ) := 4*K₀+1
def width (K₀ : ℝ) := 2*K₀+1
def band (K₀ : ℝ) := Icc (-(width K₀)) (width K₀)
def shiftBy (u : H g) (s : ℝ) := u+s • ones g
def recenter (u : H g) := u - mean u • ones g

theorem shift_ae (u : H g) (s : ℝ) : ∀ᵐ ξ ∂dx g, shiftBy u s ξ = u ξ+s := by
  filter_upwards [Lp.coeFn_add u (s • ones g),Lp.coeFn_smul s (ones g),ones_ae (g := g)]
    with ξ ha hb hc
  rw [shiftBy,ha,Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul,hc,mul_one]

theorem shift_ident (u : H g) : shiftBy (recenter u) (mean u) = u :=
  sub_add_cancel _ _

theorem recenter_ae (u : H g) : ∀ᵐ ξ ∂dx g, u ξ = recenter u ξ + mean u := by
  have hh := shift_ae (recenter u) (mean u)
  rwa [shift_ident] at hh

theorem mean_bound (hg : Allowed g) (hu : BoundedBy u K) : |mean u| ≤ K := by
  rw [mean,abs_div,abs_of_pos (dx_pos hg),div_le_iff₀ (dx_pos hg)]
  exact norm_integral_le_of_norm_le_const (f := ⇑u) (C := K) (μ := dx g) hu

theorem recentered (hg : Allowed g) (hu : BoundedBy u K) : recenter u ∈ centered g K := by
  have he : ⇑(recenter u) =ᵐ[dx g] fun ξ => u ξ - mean u := by
    filter_upwards [recenter_ae u] with ξ hh
    exact eq_sub_iff_add_eq.mpr hh.symm
  constructor
  · rw [mean,integral_congr_ae he,integral_sub ((Lp.memLp u).integrable (by norm_num))
      (integrable_const _),integral_const,smul_eq_mul,mean,mul_div_cancel₀ _ (dx_pos hg).ne',
      sub_self,zero_div]
  filter_upwards [hu,he] with ξ hx hy
  rw [hy,two_mul]
  exact (abs_sub _ _).trans (add_le_add hx (mean_bound hg hu))

variable {K₀ : ℝ}

theorem width_pos (hk : 0 < K₀) : 0 < width K₀ := by unfold width;positivity

theorem within_band (hg : Allowed g) (hk : 0 < K₀) (hu : BoundedBy u K₀) :
    mean u ∈ band K₀ := abs_le.mp ((mean_bound hg hu).trans
      (show K₀ ≤ width K₀ by unfold width;linarith only [hk]))

theorem shifted_bound (hu : u ∈ centered g K₀) (hs : s ∈ band K₀) :
    BoundedBy (shiftBy u s) (enlarged K₀) := by
  filter_upwards [hu.2,shift_ae u s] with ξ hh he
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hh (abs_le.mpr hs)).trans_eq (by
    unfold enlarged width;ring))

theorem shift_gap {C : ℝ} (u : H g) (hc : 1 ≤ C) (hst : s < t) :
    Gap C (t-s) (shiftBy u t) (shiftBy u s) := by
  filter_upwards [shift_ae u t,shift_ae u s] with ξ hh he
  rw [hh,he,add_sub_add_left_eq_sub]
  exact ⟨le_rfl,le_mul_of_one_le_left (sub_nonneg.mpr hst.le) hc⟩

end Settings

end Datum
end HeatSelection.Switch
