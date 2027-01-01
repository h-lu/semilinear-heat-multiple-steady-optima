module

public import HeatProof.TimeTranslations

/-!
# The translated terminal limit and its prescribed growing heat component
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
open Bounds
variable {D : Datum g} {K a b t : ℝ} {W : ℕ → D.Well} {T s : ℕ → ℝ}
    {U : ℕ → ℝ → E g} {X : ℝ → E g} {σ : ℕ → ℕ} (p : Mode g)


def Arrival (p : Mode g) (D : Datum g) (X : ℝ → E g) :=
  D.reference.Motion univ X ∧
    (∃ C : ℝ, ∀ r ≤ 0, ‖X r‖ ≤ C) ∧
    (∃ C : ℝ, ∀ r, ‖(X r).2-p.signal D r‖ ≤ C)

namespace Transit
variable (h : Transit W K T U)
include h

theorem time_left : Tendsto (fun n => T n-gate p W T n) atTop atTop := by
  simpa only [gate,sub_sub_cancel] using p.lag_top h.small

theorem gate_bound (ht : Tendsto (gate p W T) atTop atTop)
    (hl : OnIntervals univ (pull (gate p W T) U) X) (r : ℝ) :
    ‖X r‖ ≤ envelope D K+surge D p r := by
  apply le_of_tendsto (hl.pointwise (mem_univ r)).norm
  filter_upwards [times ht (h.time_left p) r r,h.slim] with n hn hh
  have hi : gate p W T n+r ∈ Icc 0 (T n) := hn (left_mem_Icc.mpr le_rfl)
  have he := (h.finite n).bound hh p hi
  rwa [show p.lag (W n)-(T n-(gate p W T n+r)) = r by unfold gate;ring] at he

theorem signal_bound (ht : Tendsto (gate p W T) atTop atTop)
    (hl : OnIntervals univ (pull (gate p W T) U) X) (r : ℝ) :
    ‖(X r).2-p.signal D r‖ ≤ 7*(K+ceilingN D)*‖ones g‖ := by
  choose v hv using fun n => homogeneous D.hg (h.finite n).time (W n).terminal
  let s n := T n-(gate p W T n+r)
  have hs : Tendsto (fun n => p.lag (W n)-s n) atTop (𝓝 r) := by
    simp only [s,gate,show ∀ x y : ℝ, y-(x-(x-y+r)) = r by intros;ring]
    exact tendsto_const_nhds
  have hi : ∀ᶠ n in atTop, gate p W T n+r ∈ Icc 0 (T n) :=
    (times ht (h.time_left p) r r).mono fun _ hh => hh (left_mem_Icc.mpr le_rfl)
  have he := p.trace_limit (U := v) h.small hs
    (hi.mono fun n hh => (hv n).restrict (sub_nonneg.mpr hh.2) (sub_le_self _ hh.1))
  apply le_of_tendsto (((hl.pointwise (mem_univ r)).snd_nhds.sub he).norm)
  filter_upwards [hi,h.slim] with n hn hh
  exact ((h.finite n).remainder hh (hv n) hn).norm_le

theorem arrival (ht : Tendsto (gate p W T) atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ X, Arrival p D X ∧
      OnIntervals univ (pull (gate p (W ∘ σ) (T ∘ σ)) (U ∘ σ)) X := by
  obtain ⟨σ,hσ,X,hX,hl⟩ := h.extract p ht (h.time_left p) (Eventually.of_forall fun _ => le_rfl)
  have hh := h.subseq hσ
  have hu : Tendsto (gate p (W ∘ σ) (T ∘ σ)) atTop atTop := ht.comp hσ.tendsto_atTop
  exact ⟨σ,hσ,X,⟨hX,⟨_,fun r hr => (hh.gate_bound p hu hl r).trans
    (add_le_add le_rfl (surge_mono D p hr))⟩,_,hh.signal_bound p hu hl⟩,hl⟩

end Transit

end Datum.Well
end HeatSelection.Switch
