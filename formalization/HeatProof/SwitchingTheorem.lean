module

public import HeatProof.SelectedRegimes

/-!
# Theorem 1.3 for the fixed semilinear family
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
open Switch Switch.Datum Switch.Datum.Settings Switch.Datum.Settings.Oriented

theorem theorem_1_3 (g : Geometry) (hg : Allowed g) (K₀ : ℝ) (hK : 0 < K₀)
    (N : Space g → ℝ) (hN : Test (annulus g) N) (hn : ∀ ξ, 0 ≤ N ξ) (hne : N ≠ 0) :
    ∃ (ε₀ : ℝ) (β₀ : ℝ → ℝ), 0 < ε₀ ∧ (∀ ε : ℝ, 0 < ε → ε < ε₀ → 0 < β₀ ε) ∧
    ∃ (choose : ℝ → ℝ → Tuning g) (c C : ℝ), 0 < c ∧ 0 < C ∧
      (∀ ε β : ℝ, InRange ε₀ β₀ ε β →
        let q := choose ε β
        let P := family g N ε β q.Λ
        TwoWells P K₀ q ∧ Selection P q K₀ ε c C) ∧
      Third ε₀ β₀ choose := by
  let D : Datum g := ⟨hg,N,hN,hn,hne⟩
  obtain ⟨P,A,hA,hp⟩ := D.selection_data hK
  obtain ⟨e,he,hh⟩ := hp.and P.shear
  have h₀ : min e 1 ≤ 1 := min_le_right _ _
  refine ⟨min e 1,D.betaCap,lt_min he one_pos,fun _ hε _ => D.cap_pos hε,
    D.select,graphMin P,graphMax P A,graphMin_pos P,graphMax_pos P hK hA,
    ?_,D.joint_third h₀⟩
  intro ε β hr
  obtain ⟨w,hw,hb,ht⟩ := select_eq (range_of_in h₀ hr)
  obtain ⟨⟨o,ho⟩,hs⟩ := hh w (hw.trans_lt (lt_min_iff.mp hr.2.1).1)
  dsimp only
  rw [ht,← hw,← hb]
  exact ⟨ho,o.selection hK (hs o.toPrepared)⟩

end HeatSelection
