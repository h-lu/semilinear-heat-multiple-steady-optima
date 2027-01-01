module

public import HeatProof.TurnRecovery

/-!
# Energy decreases with position at fixed linearized velocity
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

namespace Turning
variable {h} {η : ℝ} (j : h.Turning r) (u : h.Flat η)
include j u


theorem along_level (hx : InCone m r x) (hy : InCone m r y)
    (hv : h.velocity false x = h.velocity false y) (hq : x.1 ≤ y.1) :
    h.energy y ≤ h.energy x := by
  let f (s : ℝ) := x+s • (y-x)
  have hd (s : ℝ) : HasDerivAt f (y-x) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (y-x)).const_add x
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (h.energy ∘ f) (h.grad (f s) (y-x)) s :=
    (h.energy_deriv ((hx.segment hy hs).2.1.trans j.small)).comp_hasDerivAt s (hd s)
  have hh : ContinuousOn (h.energy ∘ f) (Icc 0 1) :=
    fun s hs => (he s hs).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hl⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one hh
    (fun t ht => he _ (Ioo_subset_Icc_self ht))
  have ht : 0 < h.velocity false vertical := (by norm_num : (0:ℝ) < 1/2).trans_le
    (u.dial_positive false)
  have hz : h.velocity false (y-x) = 0 := by rw [map_sub,hv,sub_self]
  have hk : h.velocity false vertical*h.grad (f s) (y-x) =
      h.density (f s)*((h.dynamics (f s)).1*h.velocity false (y-x)-
        h.accel (f s)*(y.1-x.1)) := by
    rw [h.hamilton_eq,accel,Function.comp_apply,h.velocity_split false (h.dynamics (f s)),
      h.velocity_split false (y-x),Prod.fst_sub,Prod.snd_sub]
    ring
  rw [hz,mul_zero,zero_sub] at hk
  have hi := j.accel_pos (hx.segment hy (Ioo_subset_Icc_self hs))
  have hg : h.grad (f s) (y-x) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ ht
    rw [hk]
    exact mul_nonpos_of_nonneg_of_nonpos (h.density_pos _).le
      (neg_nonpos.mpr (mul_nonneg hi.le (sub_nonneg.mpr hq)))
  simp only [Function.comp_apply,f,one_smul,add_sub_cancel,zero_smul,add_zero,sub_zero,div_one] at hl
  exact sub_nonpos.mp (hl.symm.trans_le hg)

theorem faster (hx : InCone m r x) (hy : InCone m r y)
    (he : h.energy x < h.energy y) (hv : h.velocity false x = h.velocity false y) :
    h.velocity false (h.dynamics y) < h.velocity false (h.dynamics x) := by
  exact j.accel_larger u hx.2.1 hy.2.1 hv
    (lt_of_not_ge fun hh => he.not_ge (j.along_level u hx hy hv hh))

end Turning

end Datum.Bounds.Patch
end HeatSelection.Switch
