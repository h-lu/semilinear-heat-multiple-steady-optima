module

public import HeatProof.ShotRemainder

/-!
A uniform bound before and throughout the translated terminal window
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
namespace Datum.Well
variable {D : Datum g} (w : D.Well) {T R s t : ℝ} {x : H g} {y p : Path g} {u : Input g}


open Bounds

def envelope (D : Datum g) (K : ℝ) := (12*(K+ceilingN D))*‖ones g‖
def surge (D : Datum g) (p : Mode g) (r : ℝ) :=
  Real.exp (p.rate*r)*(D.threshold*‖bump D.test‖)

theorem surge_mono (D : Datum g) (p : Mode g) : Monotone (surge D p) := by
  intro t s hs
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs p.pos.le))
    (mul_nonneg D.threshold_pos.le (norm_nonneg _))

theorem surge_zero (D : Datum g) (p : Mode g) : Tendsto (surge D p) atBot (𝓝 0) := by
  unfold surge
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atBot p.pos)).mul_const (D.threshold*‖bump D.test‖)

variable {K M A B : ℝ} {X : ℝ → E g}
namespace Shot
variable {w} (h : w.Shot K T X)
include h

theorem drive_norm (hw : w.Slim) (p : Mode g) (ht : t ∈ Icc 0 T) :
    ‖w.params.drive (X t)‖ ≤ 10*(K+ceilingN D)*‖ones g‖ + surge D p (p.lag w-(T-t)) := by
  apply (norm_sub_le _ _).trans
  change _ + ‖w.ε • Shape (X t).1‖ ≤ _
  rw [norm_smul_of_nonneg w.ep.le]
  have hh : w.ε * ‖Shape (X t).1‖ ≤ 3*(K+ceilingN D)*‖ones g‖ := by
    have h₁ := mul_le_mul_of_nonneg_left
      ((shape_norm _).trans (h.scaled hw ht).1.norm_le) w.ep.le
    rwa [← mul_assoc,mul_div_cancel₀ _ w.ep.ne'] at h₁
  change ‖inside D.hg (X t).2‖ + w.ε * ‖Shape (X t).1‖ ≤ _
  unfold surge
  linarith only [hh,inside_le D.hg (X t).2,h.adjoint_norm hw p ht]

theorem bound (hw : w.Slim) (p : Mode g) (ht : t ∈ Icc 0 T) :
    ‖X t‖ ≤ envelope D K + surge D p (p.lag w-(T-t)) := by
  have hp := ceilingN_pos D
  have hj := h.nn
  have he := D.threshold_pos
  have hm : 0 ≤ surge D p (p.lag w-(T-t)) := by unfold surge;positivity
  have ha := mul_nonneg hp.le (norm_nonneg (ones g))
  have hb := mul_nonneg hj (norm_nonneg (ones g))
  have hn := (h.forward ht).forced D.hg
    (show 0 ≤ 10*(K+ceilingN D)*‖ones g‖ + surge D p (p.lag w-(T-t)) by positivity)
    (by
      intro r hr
      exact (h.drive_norm hw p (Icc_subset_Icc_right ht.2 hr)).trans
        (add_le_add_right (surge_mono D p (by linarith only [hr.2])) _))
  unfold firstPart at hn
  unfold envelope
  apply max_le
  · linarith only [hn,h.state.norm_le,ha,hb]
  unfold surge
  linarith only [h.adjoint_norm hw p ht,ha,hb]

end Shot

end Datum.Well
end HeatSelection.Switch
