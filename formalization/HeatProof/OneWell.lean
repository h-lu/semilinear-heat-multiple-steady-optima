module

public import HeatProof.SingleTube

/-!
# Sufficiency of the three tests for the original one-well conclusion
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T r μ η C δ R S K B L : ℝ}
    {y z p v q h l : Path g} {u : Input g} {w : Representative g} {c : U g}
    {D : Linearized P a b} {hp : Model P}

theorem Tracks.uniform (ht : Tracks hp S a η) (hL : 0 < L) :
    ∀ᶠ K : ℝ in atTop, ∀ ⦃T : ℝ⦄ ⦃x : H g⦄ ⦃u : Input g⦄ ⦃y p : Path g⦄,
      System hp T x u y p S → (∀ t ∈ Icc L (T-L), dist (y t) a < η) →
      AtWell P T u y a K K⁻¹ := by
  obtain ⟨A,μ,hA,hμ,h⟩ := ht L hL
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop μ⁻¹] with K hk hk'
  intro T x u y p hy hh
  exact (h hy hh).mono hA.le hk ((inv_le_comm₀ (hA.trans_le hk) hμ).mpr hk')

theorem AllTests.oneWell (hat : AllTests P) (hp : Model P) (hS : (optima P).Finite) :
    OneWell P := by
  have hw : (wells P).Finite := hS.image _
  intro R hR
  obtain ⟨S,hS',hs⟩ := hp.optimal_system hR
  have hu : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ a ∈ wells P, Tracks hp S a η := by
    refine (eventually_all_finite hw).mpr fun a ha => ?_
    obtain ⟨c,b,ht⟩ := hp.triple ha
    obtain ⟨δ,hδ,hh⟩ := ht.tracks hp (hat.2 a ha) hS'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with η hη
    exact hh.mono (mem_Iio.mp hη).le
  obtain ⟨η,hη,hsep,hh⟩ := ((show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from
    self_mem_nhdsWithin).and ((well_separation hw).and hu)).exists
  obtain ⟨L,hL,hl⟩ := hat.1.interior hp R hR η hη
  have hu' : ∀ᶠ K : ℝ in atTop, ∀ a ∈ wells P, ∀ ⦃T : ℝ⦄ ⦃x : H g⦄
      ⦃u : Input g⦄ ⦃y p : Path g⦄, System hp T x u y p S →
      (∀ t ∈ Icc L (T-L), dist (y t) a < η) → AtWell P T u y a K K⁻¹ :=
    (eventually_all_finite hw).mpr fun a ha => (hh a ha).uniform hL
  obtain ⟨K,hK,hk⟩ := ((eventually_gt_atTop 0).and hu').exists
  refine ⟨K,K⁻¹,hK,inv_pos.mpr hK,?_⟩
  intro T ht x hx u y hy
  obtain ⟨p,hs'⟩ := hs hx hy
  have hi := Icc_subset_Icc hL.le (sub_le_self T hL.le)
  have h₁ : ∀ t ∈ Icc L (T-L), Metric.infDist (y t) (wells P) < η :=
    fun t h => hl T ht x hx u y hy t (hi h)
      (le_min h.1 (by linarith only [h.2]))
  obtain ⟨a,ha,h₂⟩ := single_tube hp.wells_nonempty hsep (hs'.state.2.2.1.mono hi) h₁
  exact ⟨a,ha,hk a ha hs' h₂⟩

end HeatSelection
