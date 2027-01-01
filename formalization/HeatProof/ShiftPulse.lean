module

public import HeatProof.ShiftPropagation

/-!
# Starting a slow lower solution after the initial homogeneous propagation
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
    {S I : Set ℝ} {Y R f j u v : Path g} {p : Mode g}


theorem mode_unit (D : Datum g) (p : Mode g) :
    ∃ v : ℝ, 0 < v ∧ (2*v) • p.φ ≤ ones g := by
  obtain ⟨M,hM,hm⟩ := cap_of_bound (p.graph.bounded D.hg)
  refine ⟨_,half_pos (inv_pos.mpr hM),?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact (ordered_smul (inv_pos.mpr hM).le (unit_upper hm)).trans_eq
    (inv_smul_smul₀ hM.ne' _)

namespace SlowTest
variable (m : D.SlowTest k)

theorem starts (p : Mode g) (hk : k < 0) (ha : 0 ≤ a) (hc : 0 < c) :
    ∃ d u : ℝ, 0 < d ∧ 0 < u ∧
      run k d 0 m.x a + (2*u) • p.φ ≤ run (-p.rate) c 0 p.φ a := by
  let r := pulse (-p.rate) c 0 a
  have hr : 0 < r := pulse_pos _ _ _ hc
  obtain ⟨d,hd,hh⟩ := ((mode_floor p).smul (half_pos hr)).covers m.x_wall
  refine ⟨d,r/4,hd,by positivity,?_⟩
  have ht := scale_mono m.x_nonneg (pulse_le hd.le
    (mul_nonpos_of_nonpos_of_nonneg hk.le (sub_nonneg.mpr ha)))
  apply (add_le_add (ht.trans hh) le_rfl).trans
  rw [← add_smul,show r/2+2*(r/4) = r by ring]
  exact le_rfl

theorem tail (hk : k < 0) (hd : 0 < d) (hc : 0 < c) :
    ∀ᶠ t in atTop, run k d 0 m.p t ≤ c • D.P := by
  obtain ⟨M,_,hM⟩ := AboveWall.dominates D.lower_P m.p_wall
  have hh := (pulse_future hk d 0).mul_const M
  rw [zero_mul] at hh
  filter_upwards [hh.eventually_le_const hc] with t ht
  apply (ordered_smul (pulse_pos k 0 t hd).le hM).trans
  rw [← mul_smul]
  exact scale_mono D.price_pos ht

theorem two_steps (p : Mode g) (hk : k < 0) (ha : 0 ≤ a) :
    ∃ d : ℝ, 0 < d ∧ ∀ b : ℝ, a ≤ b → ∃ e : ℝ, 0 < e ∧
      ∀ {Y R f j : Path g} {c : ℝ}, D.Defect (Icc 0 b) Y R f j e →
        D.Defect (Icc a b) (Y-run k d 0 m.x) (R-run k d 0 m.p)
          (f-run k d 0 m.f) (j-run k d 0 m.j) e →
        0 ≤ c → ones g ≤ Y 0 → 0 ≤ R b+c • D.P → run k d 0 m.p b ≤ c • D.P →
        ∀ t ∈ Icc a b, run k d 0 m.x t ≤ Y t+(2*c) • D.Y := by
  obtain ⟨v,hv,hu⟩ := mode_unit D p
  obtain ⟨d,u,hd,hu',hs⟩ := m.starts p hk ha hv
  refine ⟨d,hd,fun b hb => ?_⟩
  obtain ⟨e,he,hl⟩ := D.positive_step p 0 b hv
  obtain ⟨e',he',hr⟩ := D.positive_step p a b hu'
  refine ⟨_,lt_min he he',?_⟩
  intro Y R f j c h₁ h₂ hc hy hrb hp t ht
  have hq := hl (h₁.mono (min_le_left _ _)) hc (hu.trans (hy.trans
    (le_add_of_nonneg_right (scale_nonneg hc D.state_pos)))) hrb a ⟨ha,hb⟩
  have hj := hs.trans hq
  have hw : 0 ≤ (Y-run k d 0 m.x) a+(2*c) • D.Y - (2*u) • p.φ := by
    rw [Pi.sub_apply,two_mul c,add_smul]
    convert add_nonneg (sub_nonneg.mpr hj) (scale_nonneg hc D.state_pos) using 1
    abel
  have hz : 0 ≤ (R-run k d 0 m.p) b+(2*c) • D.P := by
    rw [Pi.sub_apply,two_mul c,add_smul]
    convert add_nonneg hrb (sub_nonneg.mpr hp) using 1
    abel
  have hq' := hr (h₂.mono (min_le_right _ _)) (by positivity) (sub_nonneg.mp hw) hz t ht
  rw [Pi.sub_apply,sub_add_eq_add_sub] at hq'
  exact sub_nonneg.mp ((scale_nonneg (pulse_pos _ _ _ hu').le (mode_nn D.hg p)).trans hq')

end SlowTest
end Datum
end HeatSelection.Switch
