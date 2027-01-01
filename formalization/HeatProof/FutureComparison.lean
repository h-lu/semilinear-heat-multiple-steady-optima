module

public import HeatProof.SlowComparison

/-!
# Forward lower propagation for positive changes of initial data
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


theorem future (hk : k < 0) (hy : ∀ r ≥ a, 0 ≤ Y r) (hr : ∀ r ≥ a, 0 ≤ R r)
    (hd : 0 < d) (he : d • m.x ≤ Y a)
    (hu : D.Cooperative (Ici a) (Y-run k d a m.x) (R-run k d a m.p) f j) :
    ∀ r ≥ a, run k d a m.x r ≤ Y r ∧ run k d a m.p r ≤ R r := by
  obtain ⟨c,hc,hc'⟩ := m.seed (S := Ici a) (a := a) hy hd
    (fun _ h => mul_nonpos_of_nonpos_of_nonneg hk.le (sub_nonneg.mpr h))
  have hb : 0 ≤ (Y-run k d a m.x) a := by
    rw [Pi.sub_apply,run_start]
    exact sub_nonneg.mpr he
  obtain ⟨M,_,hM⟩ := AboveWall.dominates D.lower_P m.p_wall
  have hv := (pulse_future hk d a).mul_const M
  rw [zero_mul] at hv
  have hf (u : ℝ) (hi : 0 < u) : ∀ᶠ r in atTop, -u • D.P ≤ (R-run k d a m.p) r := by
    filter_upwards [eventually_ge_atTop a,hv.eventually_le_const hi] with r hl hv
    rw [Pi.sub_apply,neg_smul,neg_le_sub_iff_le_add,run]
    apply le_trans _ (le_add_of_nonneg_left (hr _ hl))
    refine (ordered_smul (pulse_pos _ _ _ hd).le hM).trans ?_
    rw [← mul_smul]
    exact scale_mono D.price_pos hv
  intro r hl
  have he' := hu.future hb hc hc' hf hl
  exact ⟨sub_nonneg.mp he'.1,sub_nonneg.mp he'.2⟩

theorem admits (hk : k < 0) (hy : ∀ r ≥ a, 0 ≤ Y r) (hr : ∀ r ≥ a, 0 ≤ R r)
    (ha : AboveWall (Y a)) (h : Forward (Ici a) Y (inside D.hg ∘ R))
    (e : Reverse (Ici a) R (D.feedback ∘ Y)) :
    ∃ d : ℝ, 0 < d ∧ ∀ r ≥ a,
      run k d a m.x r ≤ Y r ∧ run k d a m.p r ≤ R r := by
  obtain ⟨u,hu,he⟩ := ha.covers m.x_wall
  obtain ⟨l,hl,hh⟩ := m.amplitude
  let d := min u l
  have hd : 0 < d := lt_min hu hl
  have hs (r : ℝ) (hr : a ≤ r) := mul_nonpos_of_nonpos_of_nonneg hk.le (sub_nonneg.mpr hr)
  have hv := m.supports (a := a) hd (fun r hr => hh _ ⟨(pulse_pos _ _ _ hd).le,
    (pulse_le hd.le (hs _ hr)).trans (min_le_right _ _)⟩) h e
  exact ⟨d,hd,m.future hk hy hr hd ((scale_mono m.x_nonneg (min_le_left _ _)).trans he) hv⟩

end SlowTest

end Datum
end HeatSelection.Switch
