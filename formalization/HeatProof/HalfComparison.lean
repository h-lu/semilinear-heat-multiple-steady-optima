module

public import HeatProof.CoupledComparison

/-!
# Sending a comparison endpoint to infinity with a vanishing multiple of the ground pair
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


theorem remove_offset (x y : H g) (h : ∀ c : ℝ, 0 < c → 0 ≤ x+c • y) : 0 ≤ x := by
  have hi : Tendsto (fun c => c) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (tendsto_const_nhds (x := x) (f := 𝓝[>] (0:ℝ))).add
    (hi.smul (tendsto_const_nhds (x := y)))
  rw [zero_smul,add_zero] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun c hc => h c hc)

namespace Cooperative
variable (h : D.Cooperative S Y R f j)
include h

theorem half (_ht : t ∈ S) (hs : Convex ℝ S) (hc : 0 ≤ c)
    (h₀ : ∀ r ∈ S, -c • D.Y ≤ Y r)
    (ha : ∀ d : ℝ, 0 < d → ∃ a ∈ S, a ≤ t ∧ -d • D.Y ≤ Y a)
    (hb : ∀ d : ℝ, 0 < d → ∃ b ∈ S, t ≤ b ∧ -d • D.P ≤ R b) :
    0 ≤ Y t ∧ 0 ≤ R t := by
  have hm (d : ℝ) (hd : 0 < d) : 0 ≤ Y t+d • D.Y ∧ 0 ≤ R t+d • D.P := by
    obtain ⟨a,ha',hat,h₁⟩ := ha d hd
    obtain ⟨b,hb',hbt,h₂⟩ := hb d hd
    have hi := hs.ordConnected.out ha' hb'
    rw [neg_smul,neg_le_iff_add_nonneg] at h₁ h₂
    have hh := ((h.mono hi).offset_axis hd.le).nonneg h₁ h₂
      ⟨c,hc,fun r hr => (h₀ r (hi hr)).trans
        (le_add_of_nonneg_right (scale_nonneg hd.le D.state_pos))⟩
    exact ⟨hh.1 t ⟨hat,hbt⟩,hh.2 t ⟨hat,hbt⟩⟩
  exact ⟨remove_offset _ D.Y (fun d hd => (hm d hd).1),
    remove_offset _ D.P (fun d hd => (hm d hd).2)⟩

omit h in
theorem past (h : D.Cooperative (Iic b) Y R f j) (hb : 0 ≤ R b) (hc : 0 ≤ c)
    (h₀ : ∀ r ≤ b, -c • D.Y ≤ Y r)
    (ha : ∀ d : ℝ, 0 < d → ∀ᶠ a in atBot, -d • D.Y ≤ Y a) (ht : t ≤ b) :
    0 ≤ Y t ∧ 0 ≤ R t := by
  refine h.half ht (convex_Iic _) hc h₀ ?_ (fun d hd => ⟨b,le_rfl,ht,?_⟩)
  · intro d hd
    obtain ⟨a,ha,hh⟩ := ((eventually_le_atBot t).and (ha d hd)).exists
    exact ⟨a,ha.trans ht,ha,hh⟩
  rw [neg_smul]
  exact (neg_nonpos.mpr (scale_nonneg hd.le D.price_pos)).trans hb

omit h in
theorem future (h : D.Cooperative (Ici a) Y R f j) (ha : 0 ≤ Y a) (hc : 0 ≤ c)
    (h₀ : ∀ r ≥ a, -c • D.Y ≤ Y r)
    (hb : ∀ d : ℝ, 0 < d → ∀ᶠ b in atTop, -d • D.P ≤ R b) (ht : a ≤ t) :
    0 ≤ Y t ∧ 0 ≤ R t := by
  refine h.half ht (convex_Ici _) hc h₀ (fun d hd => ⟨a,le_rfl,ht,?_⟩) ?_
  · rw [neg_smul]
    exact (neg_nonpos.mpr (scale_nonneg hd.le D.state_pos)).trans ha
  intro d hd
  obtain ⟨b,hb,hh⟩ := ((eventually_ge_atTop t).and (hb d hd)).exists
  exact ⟨b,ht.trans hb,hb,hh⟩

end Cooperative

end Datum
end HeatSelection.Switch
