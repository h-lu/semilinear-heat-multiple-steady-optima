module

public import HeatProof.ComparisonLoad

/-!
# Propagation of positive lower bounds at both ends of the reference motion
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
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}

variable {S I : Set ℝ} {Y R f j u v : Path g} {p : Mode g}

namespace SlowTest
variable (m : D.SlowTest k)


theorem seed (hy : ∀ r ∈ S, 0 ≤ Y r)
    (hd : 0 < d) (he : ∀ r ∈ S, k*(r-a) ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r ∈ S, -c • D.Y ≤ (Y-run k d a m.x) r := by
  obtain ⟨l,hl,hh⟩ := AboveWall.dominates D.lower_Y m.x_wall
  refine ⟨_,(mul_pos hd hl).le,fun r hr => ?_⟩
  rw [Pi.sub_apply,neg_smul,neg_le_sub_iff_le_add,run,mul_smul]
  exact ((scale_mono m.x_nonneg (pulse_le hd.le (he _ hr))).trans
    (ordered_smul hd.le hh)).trans (le_add_of_nonneg_left (hy r hr))

theorem past (hk : 0 < k) (hy : ∀ r ≤ b, 0 ≤ Y r) (hp : AboveWall (R b))
    (h : Forward (Iic b) Y (inside D.hg ∘ R)) (e : Reverse (Iic b) R (D.feedback ∘ Y)) :
    ∃ d : ℝ, 0 < d ∧ ∀ r ≤ b,
      run k d b m.x r ≤ Y r ∧ run k d b m.p r ≤ R r := by
  obtain ⟨a,ha,he⟩ := hp.covers m.p_wall
  obtain ⟨l,hl,hh⟩ := m.amplitude
  let d := min a l
  have hd : 0 < d := lt_min ha hl
  have hs (r : ℝ) (hr : r ≤ b) := mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hr)
  have hu := m.supports (a := b) hd (fun r hr => hh _ ⟨(pulse_pos _ _ _ hd).le,
    (pulse_le hd.le (hs _ hr)).trans (min_le_right _ _)⟩) h e
  obtain ⟨c,hc,hc'⟩ := m.seed (S := Iic b) (a := b) hy hd hs
  have hb : 0 ≤ (R-run k d b m.p) b := by
    rw [Pi.sub_apply,run_start]
    exact sub_nonneg.mpr ((scale_mono m.p_nonneg (min_le_left _ _)).trans he)
  obtain ⟨M,_,hM⟩ := AboveWall.dominates D.lower_Y m.x_wall
  have hv := (pulse_past hk d b).mul_const M
  rw [zero_mul] at hv
  have hf (u : ℝ) (hi : 0 < u) : ∀ᶠ r in atBot, -u • D.Y ≤ (Y-run k d b m.x) r := by
    filter_upwards [eventually_le_atBot b,hv.eventually_le_const hi] with r hr hv
    rw [Pi.sub_apply,neg_smul,neg_le_sub_iff_le_add,run]
    apply le_trans _ (le_add_of_nonneg_left (hy _ hr))
    refine (ordered_smul (pulse_pos _ _ _ hd).le hM).trans ?_
    rw [← mul_smul]
    exact scale_mono D.state_pos hv
  refine ⟨d,hd,fun r hr => ?_⟩
  have hv := hu.past hb hc hc' hf hr
  exact ⟨sub_nonneg.mp hv.1,sub_nonneg.mp hv.2⟩

end SlowTest

end Datum
end HeatSelection.Switch
