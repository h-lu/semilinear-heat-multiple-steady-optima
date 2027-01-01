module

public import HeatProof.ThresholdData

/-!
# Identification of the negative side using the nonzero steady state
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

open Prepared
namespace Oriented
variable {P} (o : P.Oriented A w)
include o


theorem a_bound : BoundedBy w.a K :=
  w.bounded.mono ((le_add_of_nonneg_right w.d_pos.le).trans (o.bounded.trans o.large))

theorem anchor :
    ∃ f : H g, BoundedBy f K ∧ Gap P.cone (P.displacement w) 0 f ∧
      -2*w.d < o.sigma f ∧ o.sigma f < 0 := by
  let r := P.displacement w
  have hr : 0 < r := P.displacement_pos w
  let f := w.a-r • ones g
  have he := P.displacement_eq w
  change r*_ = _ at he
  have hf : BoundedBy f K := by
    have hu := scale_bounded (unit_bounded g) r
    rw [Real.norm_eq_abs,abs_of_pos hr,mul_one] at hu
    exact (w.bounded.sub hu).mono ((add_le_add le_rfl (P.displacement_le w)).trans
      (o.bounded.trans o.large))
  have hn : ∀ᵐ ξ ∂dx g, w.a ξ ≤ 0 := by
    obtain ⟨B,_,hb,_,hz⟩ := o.h.valid.fits.negative
    filter_upwards [hb,dx_ae g] with ξ he hξ
    rw [← he]
    exact (hz ξ hξ).le
  have hg : Gap P.cone r 0 f := by
    have hc := mul_le_mul_of_nonneg_right
      (show 1+Datum.size g*P.anchorFactor ≤ P.cone from le_max_right _ _) hr.le
    filter_upwards [hn,w.bounded,Lp.coeFn_zero ℝ 2 (dx g),ones_ae (g := g),
      Lp.coeFn_sub w.a (r • ones g),Lp.coeFn_smul r (ones g)] with ξ ha hx hz hh h₁ h₂
    rw [hz,Pi.zero_apply,show f ξ = _ from h₁,Pi.sub_apply,h₂,Pi.smul_apply,smul_eq_mul,hh]
    exact ⟨by linarith only [ha],by linarith only [(abs_le.mp hx).1,hc,congrArg (fun z => Datum.size g*z) he]⟩
  have hs := o.sigma_bound o.a_bound hf
  rw [o.sigma_site o.a_bound,show w.a-f=r • ones g from sub_sub_cancel _ _,
    norm_smul_of_nonneg hr.le] at hs
  unfold anchorFactor at he
  exact ⟨f,hf,hg,by linarith only [abs_le.mp hs,he,hr,w.d_pos],
    by linarith only [abs_le.mp hs,he,hr,w.d_pos]⟩

end Oriented

end Settings

end Datum
end HeatSelection.Switch
