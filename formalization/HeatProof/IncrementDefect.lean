module

public import HeatProof.SlowGain

/-!
# Verification of both perturbed order inequalities on the required intervals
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
variable {D : Datum g} {w : D.Well} {K T z M C s t r k e a b c d : ℝ}
    {X Y : ℝ → E g} {S : Set ℝ} {p : Mode g}

namespace Increment
variable (i : w.Increment K T X Y)
include i


omit i in
theorem size_le (w : D.Well) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (he : defectSize w.ε C M ≤ e) : w.ε*M ≤ e := by
  unfold defectSize at he
  exact le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right w.ep.le (by linarith only [hc] : 1 ≤ C+2)) hm) he

theorem defect (ht : b ≤ T) (hc : 0 ≤ C) (hy : ∀ r ∈ Icc 0 b, BoundedBy (Y r).2 C)
    (hM : 0 ≤ M) (hm : ∀ r ∈ Icc 0 b, PairBound (deltaPath z X Y r) M)
    (he : defectSize w.ε C M ≤ e) :
    D.Defect (Icc 0 b) (firstPart (deltaPath z X Y)) (lastPart (deltaPath z X Y))
      (w.driveDiff z X Y) (w.loadDiff z X Y) e := by
  refine ⟨i.forward z (Icc_subset_Icc_right ht),i.backward z (Icc_subset_Icc_right ht),
    ⟨M,hM,fun t hs => (hm _ hs).1⟩,
    fun t hs => drive_increment _ (hm _ hs).1 (size_le w hc hM he),fun t hs => ?_⟩
  have hh := source_order (x := 0) (y := 0) i.slim hc (hy t hs) (hm _ hs) he (by
    filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ hξ r _
    rw [hξ,Pi.zero_apply,mul_zero])
  rwa [sub_zero,sub_zero] at hh

theorem shifted {m : D.SlowTest k} (hk : k < 0) (hd : 0 < d) (ha : 0 ≤ a)
    (ht : b ≤ T) (hc : 0 ≤ C) (hy : ∀ r ∈ Icc 0 b, BoundedBy (Y r).2 C)
    (hM : 0 ≤ M) (hm : ∀ r ∈ Icc 0 b, PairBound (deltaPath z X Y r) M)
    (he : defectSize w.ε C M ≤ e)
    (hu : w.Supports m s) (hx : ∀ r ∈ Icc a b, BoundedBy (X r).1 s ∧ BoundedBy (Y r).1 s) :
    D.Defect (Icc a b) (firstPart (deltaPath z X Y)-run k d 0 m.x)
      (lastPart (deltaPath z X Y)-run k d 0 m.p)
      (w.driveDiff z X Y-run k d 0 m.f) (w.loadDiff z X Y-run k d 0 m.j) e := by
  have hi : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha
  refine ⟨(i.forward z (Icc_subset_Icc ha ht)).sub (profile_forward m.state d 0),
    (i.backward z (Icc_subset_Icc ha ht)).sub (profile_reverse m.price d 0),?_,?_,?_⟩
  · obtain ⟨L,hL,hl⟩ := cap_of_bound (m.state.bounded D.hg)
    refine ⟨M+d*L,by positivity,fun t hs => ((hm _ (hi hs)).1.sub ?_)⟩
    apply (scale_bounded hl _).mono
    rw [Real.norm_eq_abs,abs_of_pos (pulse_pos _ _ _ hd)]
    exact mul_le_mul_of_nonneg_right (pulse_le hd.le (mul_nonpos_of_nonpos_of_nonneg hk.le
      (sub_nonneg.mpr (ha.trans hs.1)))) hL.le
  · intro t hs
    rw [Pi.sub_apply,Pi.sub_apply,map_sub,run,run,map_smul,sub_add_eq_add_sub]
    exact sub_le_sub (drive_increment _ (hm _ (hi hs)).1 (size_le w hc hM he))
      (ordered_smul (pulse_pos _ _ _ hd).le m.input)
  intro t hs
  exact source_order i.slim hc (hy _ (hi hs)) (hm _ (hi hs)) he
    (hu.on_pulse hd (hx t hs).1 (hx t hs).2)

end Increment

end Datum.Well
end HeatSelection.Switch
