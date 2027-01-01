module

public import HeatProof.SpatialMultipliers

/-!
# Division of wall multiples by a positive graph state
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Picone
variable {f h x y A P : H g} {t : ℝ} {hg : Allowed g} {ht : 0 < t}


variable {c C : ℝ}

def Floor (A : H g) (c : ℝ) := ∀ᵐ ξ ∂dx g, c * wall g ξ ≤ A ξ

theorem Floor.strict (hA : Floor A c) (hg : Allowed g) (hc : 0 < c) :
    ∀ᵐ ξ ∂dx g, 0 < A ξ :=
  (hA.and (dx_ae g)).mono fun _ he => (mul_pos hc ((wall_pos hg).mpr he.2)).trans_le he.1

theorem Floor.ratio (hA : Floor A c) (hg : Allowed g) (hc : 0 < c)
    (hP : WallBound P C) :
    ∀ᵐ ξ ∂dx g, |P ξ/A ξ| ≤ C/c := by
  filter_upwards [hA,hA.strict hg hc,hP,dx_ae g] with ξ hx hp hy hm
  have hh : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hy)
    ((wall_pos hg).mpr hm)
  rw [abs_div,abs_of_pos hp,div_le_div_iff₀ hp hc]
  linarith only [mul_le_mul_of_nonneg_right hy hc.le,mul_le_mul_of_nonneg_left hx hh]

theorem Floor.factor (hA : Floor A c) (hg : Allowed g) (hc : 0 < c)
    (hP : WallBound P C) :
    ∃ F : Op g, ActsAs F (fun ξ => P ξ / A ξ) ∧ F A = P := by
  obtain ⟨F,hF⟩ := multiply_exists
    (b := fun ξ => P ξ/A ξ)
    (((Lp.aestronglyMeasurable P).aemeasurable.div
      (Lp.aestronglyMeasurable A).aemeasurable).aestronglyMeasurable)
    (hA.ratio hg hc hP)
  refine ⟨F,hF,Lp.ext ?_⟩
  filter_upwards [hA.strict hg hc,hF A] with ξ hp he
  rw [he,div_mul_cancel₀ _ hp.ne']

theorem Floor.smooth (hA : Floor A c) (hg : Allowed g) (hc : 0 < c) {φ : Space g → ℝ}
    (hs : ContDiff ℝ ∞ φ) : ∃ F : Op g, Diagonal F ∧
      F A = field (wall g * φ) ((wall_smooth g).mul hs).continuous := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space g) g.R).exists_bound_of_continuousOn
    hs.continuous.continuousOn
  have hw : WallBound (field (wall g * φ) ((wall_smooth g).mul hs).continuous) C := by
    filter_upwards [field_ae (f := wall g * φ) (hf := ((wall_smooth g).mul hs).continuous),dx_ae g] with ξ he hm
    have hp := (wall_pos hg).mpr hm
    rw [he,Pi.mul_apply,abs_mul,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right (hC ξ (Metric.ball_subset_closedBall hm)) hp.le
  obtain ⟨F,hF,he⟩ := hA.factor hg hc hw
  exact ⟨F,⟨_,hF⟩,he⟩

end Picone
end HeatSelection.Switch
