module

public import HeatProof.ReplaySequences

/-!
# Identification of the free exit price from convergence of the reduced values
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}
variable {V : ℕ → Input g} {Y : ℕ → Path g} {X : ℕ → H g} {Durs q : ℕ → ℝ}
variable {W : H g → ℝ} {δ : ℝ}

/-- The convergence clause of Theorem 1.1, with exactly the reviewed closed balls. -/
def ValueLimit (P : Problem g) (W : H g → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → TendstoUniformlyOn (reduced P) W atTop (Metric.closedBall 0 R)

theorem ValueLimit.point (h : ValueLimit P W) (x : H g) :
    Tendsto (fun T => reduced P T x) atTop (𝓝 (W x)) :=
  (h _ (norm_nonneg x)).tendsto_at (mem_closedBall_zero_iff.mpr le_rfl)

theorem ValueLimit.lipschitz (h : ValueLimit P W) (hp : Model P) (hR : 0 ≤ R) :
    ∃ K, LipschitzOnWith K W (Metric.closedBall 0 R) := by
  obtain ⟨K,hK,hl⟩ := hp.reduced_lipschitz R hR
  refine ⟨⟨K,hK⟩,LipschitzOnWith.of_dist_le_mul fun x hx c hc => ?_⟩
  apply le_of_tendsto ((h.point x).dist (h.point c))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
  rw [Real.dist_eq]
  exact hl ht (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hc)

theorem ValueLimit.variable_time (h : ValueLimit P W) (hp : Model P)
    (hx : Tendsto X atTop (𝓝 x)) (ht : Tendsto Durs atTop atTop) :
    Tendsto (fun n => reduced P (Durs n) (X n)) atTop (𝓝 (W x)) :=
  ((h.point x).comp ht).congr_dist (hp.reduced_move hx (ht.eventually (eventually_ge_atTop 0)))

theorem ValueLimit.domination (h : ValueLimit P W) (hp : Model P) (hy : Heat P T x u y) :
    W x ≤ excess P T u y + W (y T) := by
  apply le_of_tendsto_of_tendsto ((h.point x).comp (tendsto_atTop_add_const_left _ T tendsto_id))
    ((h.point (y T)).const_add (excess P T u y))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact hy.join_reduced hp ht

theorem ValueLimit.exit (h : ValueLimit P W) (hp : Model P) (hx : x ∈ critical P) :
    e P x = (W x : EReal) := by
  apply le_antisymm
  · apply ge_of_tendsto (EReal.tendsto_coe.mpr (h.point x))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
    exact sInf_le ⟨T,ht,rfl⟩
  obtain ⟨L,V,Y,ht,hY,hc,hx'⟩ := hp.critical_return hx
  apply le_sInf
  rintro _ ⟨T,hT,rfl⟩
  have h₁ := (h.point x).comp (tendsto_atTop_add_const_right _ T ht)
  have h₂ : Tendsto (fun n => reduced P T (Y n (L n))) atTop (𝓝 (reduced P T x)) :=
    tendsto_const_nhds.congr_dist (hp.reduced_move hx' (Durs := fun _ => T)
      (Eventually.of_forall fun _ => hT))
  have h₃ := le_of_tendsto_of_tendsto' h₁ (hc.add h₂) (fun n => (hY n).join_reduced hp hT)
  rw [zero_add] at h₃
  exact EReal.coe_le_coe_iff.mpr h₃

theorem arrival_sequence {r : ℝ} (hd : d P x c ≤ (r:EReal)) :
    ∃ (L : ℕ → ℝ) (V : ℕ → Input g) (Y : ℕ → Path g),
      (∀ n, Heat P (L n) x (V n) (Y n)) ∧
      Tendsto (fun n => Y n (L n)) atTop (𝓝 c) ∧
      ∀ n, excess P (L n) (V n) (Y n) ≤ r + Interpolation.mesh n := by
  choose L V Y hY hc he using fun n => price_approx hd
    (Interpolation.mesh_pos n) (Interpolation.mesh_pos n)
  exact ⟨L,V,Y,hY,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).le) Interpolation.mesh_tendsto),
    fun n => (he n).le⟩

theorem ValueLimit.lower (h : ValueLimit P W) (hp : Model P) (x : H g) (hc : c ∈ critical P) :
    (W x : EReal) ≤ d P x c + e P c := by
  obtain ⟨r,hr⟩ := hp.price_finite hc x
  obtain ⟨L,V,Y,hy,hl,he⟩ := arrival_sequence hr.le
  obtain ⟨R,hR⟩ := hl.norm.bddAbove_range
  have hR' := le_of_tendsto hl.norm (Eventually.of_forall fun n => hR (mem_range_self n))
  obtain ⟨K,hK⟩ := h.lipschitz hp ((norm_nonneg _).trans hR')
  have h₁ := hK.continuousOn _ (mem_closedBall_zero_iff.mpr hR')
  have h₂ := h₁.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,
    Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr (hR (mem_range_self n))⟩)
  rw [hr,h.exit hp hc,← EReal.coe_add,EReal.coe_le_coe_iff]
  have h₃ := (Interpolation.mesh_tendsto.const_add r).add h₂
  rw [add_zero] at h₃
  exact ge_of_tendsto h₃ (Eventually.of_forall fun n =>
    (h.domination hp (hy n)).trans (add_le_add_left (he n) _))

end HeatSelection
