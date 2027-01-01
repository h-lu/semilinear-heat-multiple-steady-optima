module

public import HeatProof.SheetEigenvalues

/-!
# Choosing the localization radius before the small parameters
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
namespace Datum
variable {D : Datum g} {δ a τ : ℝ} {d : Decay D}


/-- A property in this filter holds for all sufficiently small positive radii
and then, at each fixed radius, for every sufficiently small tuned well. -/
def localizing (D : Datum g) : Filter (ℝ × D.Well) where
  sets := {s | ∀ᶠ a in 𝓝[>] (0:ℝ), ForSmall (fun w : D.Well => (a,w) ∈ s)}
  univ_sets := by
    rw [mem_ofPred_eq]
    exact Eventually.of_forall fun _ => ⟨1,one_pos,fun _ _ => trivial⟩
  sets_of_superset := by
    intro s t hs hst
    rw [mem_ofPred_eq] at hs ⊢
    apply Eventually.mono hs
    rintro a ⟨k,hk,hh⟩
    exact ⟨k,hk,fun w hw => hst (hh w hw)⟩
  inter_sets := by
    intro s t hs ht
    rw [mem_ofPred_eq] at hs ht ⊢
    exact (Eventually.and hs ht).mono (fun _ h => ForSmall.and h.1 h.2)

theorem nest {Q : ℝ × D.Well → Prop} :
    (∀ᶠ z in D.localizing, Q z) ↔
    ∀ᶠ a in 𝓝[>] (0:ℝ), ForSmall (fun w : D.Well => Q (a,w)) := Iff.rfl

theorem radius_pos (D : Datum g) : ∀ᶠ z in D.localizing, 0 < z.1 := by
  apply nest.mpr
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact ⟨1,one_pos,fun _ _ => ha⟩

theorem radius_lim (D : Datum g) : Tendsto (fun z => z.1) D.localizing (𝓝 (0:ℝ)) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs => nest.mpr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs] with a ha
  exact ⟨1,one_pos,fun _ _ => ha⟩

theorem ForSmall.nested {Q : D.Well → Prop} (h : ForSmall Q) :
    ∀ᶠ z in D.localizing, Q z.2 := nest.mpr (Eventually.of_forall fun _ => h)

theorem nested_lim {W : Type} {f : D.Well → W} {l : Filter W}
    (h : ∀ w : ℕ → D.Well, AxisLimit w (-D.first) → Tendsto (fun n => f (w n)) atTop l) :
    Tendsto (fun z => f z.2) D.localizing l := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro s hs
  exact (forSmall (Q := fun w => f w ∈ s) (fun w hw => (h w hw).eventually (eventually_mem_set.mpr hs))).nested

theorem level_lim (D : Datum g) : Tendsto (fun z => z.2.l) D.localizing (𝓝 D.threshold) :=
  nested_lim (f := fun w => w.l) (fun _ h => h.small.level)

theorem epsilon_lim (D : Datum g) : Tendsto (fun z => z.2.ε) D.localizing (𝓝 0) :=
  nested_lim (f := fun w => w.ε) (fun _ h => h.eps)

theorem beta_lim (D : Datum g) : Tendsto (fun z => z.2.β) D.localizing (𝓝 0) :=
  nested_lim (f := fun w => w.β) (fun _ h => h.small.beta)

theorem axis_lim (D : Datum g) : Tendsto (fun z => z.2.pair) D.localizing (𝓝 (-D.axisPair)) :=
  nested_lim (f := fun w => w.pair) (fun _ h => h.pair_limit)

theorem contains_lim (D : Datum g) :
    ∀ᶠ z in D.localizing, PairBound (z.2.point true) z.1 := by
  apply nest.mpr
  filter_upwards [self_mem_nhdsWithin] with a ha
  apply forSmall
  intro w hw
  filter_upwards [(hw.site_zero true).2 a ha,(hw.price true).2 a ha] with n h₁ h₂
  simp only [Pi.zero_apply,sub_zero] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Datum
end HeatSelection.Switch
