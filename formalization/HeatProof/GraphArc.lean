module

public import HeatProof.FastTraces

/-!
# Integral arcs of the signed Dirichlet graph on time intervals
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}


theorem on_integrable {B : Type} [NormedAddCommGroup B] {x : ℝ → B}
    (h : ContinuousOn x S) (hs : Icc s t ⊆ S) (ht : s ≤ t) :
    IntervalIntegrable x volume s t :=
  (h.mono (show uIcc s t ⊆ S by rwa [uIcc_of_le ht])).intervalIntegrable

/-- Integrated Dirichlet equations. The same sign convention as `Graph` is used
for both components, including the backward heat operator. -/
structure Arc (V : Mat g) (S : Set ℝ) (X f : ℝ → E g) : Prop where
  cont : ContinuousOn X S
  force : ContinuousOn f S
  eq : ∀ ⦃s t⦄, Icc s t ⊆ S → s ≤ t →
    Graph V (∫ r in s..t, X r) (X t-X s-∫ r in s..t, f r)

namespace Arc

theorem mono (h : Arc V S X f) (hi : I ⊆ S) : Arc V I X f :=
  ⟨h.cont.mono hi,h.force.mono hi,fun _ _ hs => h.eq (hs.trans hi)⟩

theorem add (h : Arc V S X f) (u : Arc V S Y k) : Arc V S (X+Y) (f+k) := by
  refine ⟨h.cont.add u.cont,h.force.add u.force,?_⟩
  intro s t hs ht
  simp only [Pi.add_apply,intervalIntegral.integral_add (on_integrable h.cont hs ht)
    (on_integrable u.cont hs ht),intervalIntegral.integral_add (on_integrable h.force hs ht)
    (on_integrable u.force hs ht)]
  convert (h.eq hs ht).add (u.eq hs ht) using 1
  abel

theorem sub (h : Arc V S X f) (u : Arc V S Y k) : Arc V S (X-Y) (f-k) := by
  refine ⟨h.cont.sub u.cont,h.force.sub u.force,?_⟩
  intro s t hs ht
  simp only [Pi.sub_apply,intervalIntegral.integral_sub (on_integrable h.cont hs ht)
    (on_integrable u.cont hs ht),intervalIntegral.integral_sub (on_integrable h.force hs ht)
    (on_integrable u.force hs ht)]
  convert (h.eq hs ht).sub (u.eq hs ht) using 1
  abel

theorem smul (h : Arc V S X f) (c : ℝ) : Arc V S (c • X) (c • f) := by
  refine ⟨continuousOn_const.smul h.cont,continuousOn_const.smul h.force,?_⟩
  intro s t hs ht
  simp only [Pi.smul_apply,intervalIntegral.integral_smul,← smul_sub]
  exact (h.eq hs ht).smul c

theorem congr (h : Arc V S X f) (he : EqOn Y X S) (hf : EqOn k f S) : Arc V S Y k := by
  refine ⟨h.cont.congr he,h.force.congr hf,?_⟩
  intro s t hs ht
  have hi : uIcc s t ⊆ S := by rwa [uIcc_of_le ht]
  rw [intervalIntegral.integral_congr (he.mono hi),intervalIntegral.integral_congr (hf.mono hi),
    he (hs (right_mem_Icc.mpr ht)),he (hs (left_mem_Icc.mpr ht))]
  exact h.eq hs ht

theorem shift (h : Arc V S X f) (d : ℝ) :
    Arc V ((fun t => d+t) ⁻¹' S) (fun t => X (d+t)) (fun t => f (d+t)) := by
  have hc : Continuous (fun t : ℝ => d+t) := continuous_const.add continuous_id
  refine ⟨h.cont.comp hc.continuousOn (mapsTo_preimage _ _),
    h.force.comp hc.continuousOn (mapsTo_preimage _ _),?_⟩
  intro s t hs ht
  rw [intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_add_left]
  apply h.eq _ (add_le_add_right ht d)
  intro z hz
  have hh := hs (show z-d ∈ Icc s t from ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
  change d+(z-d) ∈ S at hh
  rwa [add_sub_cancel] at hh

theorem move (h : Arc V S X f) (A : Mat g) :
    Arc A S X (fun t => (V-A) (X t)+f t) := by
  refine ⟨h.cont,((V-A).continuous.comp_continuousOn h.cont).add h.force,?_⟩
  intro s t hs ht
  rw [intervalIntegral.integral_add
    (on_integrable (x := fun r => (V-A) (X r)) ((V-A).continuous.comp_continuousOn h.cont) hs ht)
    (on_integrable h.force hs ht),
    (V-A).intervalIntegral_comp_comm (on_integrable h.cont hs ht),sub_add_eq_sub_sub,
    sub_right_comm,← graph_add,add_sub_cancel]
  exact h.eq hs ht

end Arc

end Spectral
end HeatSelection.Switch
