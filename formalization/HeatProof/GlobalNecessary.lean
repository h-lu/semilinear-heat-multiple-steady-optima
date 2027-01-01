module

public import HeatProof.DefectTube

/-!
# Both global tests are forced by the state-only interior conclusion
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R D E M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}

theorem InteriorDistance.critical_eq (hi : InteriorDistance P) (hp : Model P)
    (hl : ValueLimit P W) : critical P = wells P := by
  refine Subset.antisymm ?_ (hp.wells_subset_critical (hi.mean hp))
  intro x hx
  by_contra hn
  have hη := (hp.wells_compact.isClosed.notMem_iff_infDist_pos hp.wells_nonempty).mp hn
  obtain ⟨E,_,he⟩ := hp.error_bound ‖x‖ 1
  obtain ⟨L,δ,_,hδ,hh⟩ := hi.defect_tube hp hl ‖x‖ E (half_pos hη)
  obtain ⟨D,V,Y,ht,hy,hc,hr⟩ := hp.critical_return hx
  have hd := (hc.add ((hl.continuous hp).continuousAt.tendsto.comp hr)).sub_const (W x)
  rw [zero_add,sub_self] at hd
  refine (half_lt_self hη).not_ge (le_of_tendsto
    ((Metric.continuous_infDist_pt (wells P)).continuousAt.tendsto.comp hr) ?_)
  filter_upwards [ht.eventually (eventually_ge_atTop L),hc.eventually_lt_const one_pos,
    hd.eventually_lt_const hδ] with n hn hc' hd'
  refine (hh le_rfl (hy n) (he le_rfl (hy n) hc'.le) ?_ _ (right_mem_Icc.mpr hn)).le
  rw [defect_full,(hy n).2.2.2.1]
  exact hd'.le

theorem InteriorDistance.strict_price (hi : InteriorDistance P) (hp : Model P)
    (hl : ValueLimit P W) (hs : (optima P).Finite)
    (hx : x ∈ wells P) (hc : c ∈ wells P) (hne : x ≠ c) :
    e P x < d P x c + e P c := by
  have hw := hp.wells_subset_critical (hi.mean hp)
  obtain ⟨r,hr⟩ := hp.price_finite (hw hc) x
  rw [hl.exit hp (hw hx),hl.exit hp (hw hc),hr,← EReal.coe_add,EReal.coe_lt_coe_iff]
  by_contra! h
  obtain ⟨η,hη,hsep⟩ := ((show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and
    (well_separation (show (wells P).Finite from hs.image _))).exists
  obtain ⟨E,_,he⟩ := hp.error_bound ‖x‖ (r+1)
  obtain ⟨L,δ,hL,hδ,hh⟩ := hi.defect_tube hp hl ‖x‖ E hη
  obtain ⟨ε,hε,hf⟩ := Metric.continuousAt_iff.mp (hl.continuous hp).continuousAt
    (δ/2) (half_pos hδ)
  obtain ⟨T,u,y,hy,hy',he'⟩ := price_approx hr.le (lt_min hη hε) (lt_min one_pos (half_pos hδ))
  obtain ⟨b,hb⟩ := mem_wells_iff.mp hx
  obtain ⟨hs',hm⟩ := (mem_optima_iff hp).mp hb
  have hs₀ := hs'.heat hp.geometry hL.le
  let z := joinAt L (fun _ => x) y
  let v := joinAt L (fun _ => b) u
  have hz : Heat P (L+T) x v z := hs₀.join hy hp
  have hz' : z (L+T) = y T := hs₀.join_end hy
  have hg : excess P (L+T) v z = excess P T u y := by
    unfold excess v z
    rw [hs₀.join_cost hy hp,cost_constant _ _ _ hL.le,hm,hi.mean hp]
    ring
  have h₁ := he le_rfl hz (by rw [hg];exact he'.le.trans (add_le_add_right (min_le_left _ _) _))
  have h₂ : defect P W v z 0 (L+T) ≤ δ := by
    rw [defect_full,hz.2.2.2.1,hz',hg]
    have hj := hf (lt_min_iff.mp hy').2
    rw [Real.dist_eq] at hj
    linarith only [h,(abs_lt.mp hj).2,he',min_le_right (1:ℝ) (δ/2)]
  obtain ⟨a,ha,ha'⟩ := single_tube hp.wells_nonempty hsep
    (hz.2.2.1.mono (Icc_subset_Icc hL.le le_rfl)) (hh le_rfl hz h₁ h₂)
  have ht := le_add_of_nonneg_right (a := L) hy.1
  have hj : dist x a < η := by simpa [z,joinAt] using ha' L (left_mem_Icc.mpr ht)
  have hxa : x = a := by
    by_contra hn
    linarith only [hη,hj,hsep x hx a ha hn]
  have hk := ha' _ (right_mem_Icc.mpr ht)
  rw [hz',← hxa,dist_comm] at hk
  linarith only [hk,(lt_min_iff.mp hy').1,dist_triangle x (y T) c,hsep x hx c hc hne]

theorem InteriorDistance.globalTests (hi : InteriorDistance P) (hp : Model P)
    (hs : (optima P).Finite) : GlobalTests P := by
  obtain ⟨W,hl⟩ := hp.has_correction
  exact ⟨⟨hi.mean hp,hi.critical_eq hp hl⟩,fun _ hx _ hc => hi.strict_price hp hl hs hx hc⟩

end HeatSelection
