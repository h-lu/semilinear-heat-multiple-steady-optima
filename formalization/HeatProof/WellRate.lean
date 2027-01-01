module

public import HeatProof.WellCalibration

/-!
# Uniform convergence to the initial well on the first half of a long minimizer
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

def WellRate (P : Problem g) (a : H g) (R K μ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧
    ∀ ⦃T : ℝ⦄ ⦃x : H g⦄ ⦃u : Input g⦄ ⦃y : Path g⦄,
      2*L ≤ T → BoundedBy x R → dist x a ≤ δ → Optimal P T x u y →
        ∀ t ∈ Icc 0 (T/2), dist (y t) a < η ∧ (L ≤ t → dist (y t) a ≤ K*Real.exp (-μ*t))

theorem ExponentialDistance.well_rate (he : ExponentialDistance P) (hp : Model P)
    (hs : (optima P).Finite) (hw : a ∈ wells P) (ha : BoundedBy a R) (hR : 0 ≤ R) :
    ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧ WellRate P a R K μ := by
  obtain ⟨W,hl⟩ := hp.has_correction
  obtain ⟨K,μ,hK,hμ,hk⟩ := he R hR
  refine ⟨2*K,μ,by positivity,hμ,?_⟩
  intro η hη
  have heta : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < η := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)
  obtain ⟨ε,hε,hε',hsep⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from
    self_mem_nhdsWithin).and (heta.and
        (well_separation (show (wells P).Finite from hs.image _)))).exists
  obtain ⟨B,hB,hb⟩ := small_layers hK hμ hε
  obtain ⟨δ,L,hδ,hL,hd⟩ :=
    hl.near_fixed hp (he.interior.mean hp) hw ha hR hB.le hε
  refine ⟨δ,max B L,hδ,hB.trans_le (le_max_left _ _),?_⟩
  intro T x u y ht hx hxa hy
  have ht₁ : B ≤ T/2 := by linarith only [ht,le_max_left B L]
  have ht₂ : L ≤ T := by linarith only [ht,le_max_right B L,hL]
  have ht' : 0 < T := by linarith only [ht₁,hB]
  have hpre := hd ht₂ hxa hy
  have hi := Icc_subset_Icc hB.le (half_le_self ht'.le)
  have hne : ∀ t ∈ Icc B (T/2), Metric.infDist (y t) (wells P) < ε := by
    intro t ht0
    exact (hk T ht' x hx u y hy t (hi ht0)).trans_lt
      (hb (le_min ht0.1 (by linarith only [ht0.2,ht₁])))
  obtain ⟨c,hc,hc'⟩ := single_tube hp.wells_nonempty hsep (hy.1.2.2.1.mono hi) hne
  have heq : c = a := by
    by_contra h
    have h₁ := hc' B (left_mem_Icc.mpr ht₁)
    have h₂ := hpre B (right_mem_Icc.mpr hB.le)
    linarith only [h₁,h₂,dist_triangle_left c a (y B),hsep c hc a hw h]
  subst c
  intro t ht0
  constructor
  · rcases le_total t B with h|h
    · exact (hpre t ⟨ht0.1,h⟩).trans hε'
    exact (hc' t ⟨h,ht0.2⟩).trans hε'
  intro h
  have hy' := hc' t ⟨(le_max_left _ _).trans h,ht0.2⟩
  have hdist : dist (y t) a ≤ Metric.infDist (y t) (wells P) := by
    by_contra! hn
    obtain ⟨c,hc,hc'⟩ := (Metric.infDist_lt_iff hp.wells_nonempty).mp hn
    have hca : c ≠ a := by rintro rfl;exact lt_irrefl _ hc'
    linarith only [hy',hc',dist_triangle_left c a (y t),hsep c hc a hw hca]
  refine (hdist.trans (hk T ht' x hx u y hy t ⟨ht0.1,ht0.2.trans (half_le_self ht'.le)⟩)).trans ?_
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (show t ≤ T-t by linarith only [ht0.2]) (neg_nonpos.mpr hμ.le))
  rw [layers,sub_zero]
  linarith only [mul_le_mul_of_nonneg_left h₁ hK.le]

end HeatSelection
