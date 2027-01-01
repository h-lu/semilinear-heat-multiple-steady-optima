module

public import HeatProof.NearSystem

/-!
# Spatial closeness from a short positive lag on the joined trajectory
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
variable {N A J d ε τ U : ℝ} {F : Path g} {V : Input g}

theorem Steady.lag_close (ha : Steady P a c) (hp : Model P)
    (hS : 0 ≤ S) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ⦃L T B C : ℝ⦄ ⦃u : Input g⦄ ⦃y p : Path g⦄,
      NearSystem hp L T u y p S C → B ≤ T →
      (∀ t ∈ Icc 0 B, dist (y t) a < η) → ∀ t ∈ Icc 1 B, BoundedBy (y t-a) δ := by
  obtain ⟨z,J,hz,_,_⟩ := (steady_iff_drift hp.geometry).mp ha
  obtain ⟨M,hM,hf⟩ := hp.reaction_size S
  let N := S+M+‖z‖
  have hN : 0 ≤ N := by unfold N;positivity
  obtain ⟨d,η,hd,hd',hη,h⟩ := lag_small g N hδ
  refine ⟨η,hη,?_⟩
  intro L T B C u y p hm ht he t h₁
  obtain ⟨v,l,F,hv,_,hw⟩ := hm.state
  have hs : 0 ≤ t-d := sub_nonneg.mpr (hd'.trans h₁.1)
  have ht' := h₁.2.trans ht
  have hx := (hv.sub (hz.frozen 0 T)).restrict hs ht'
  rw [sub_zero] at hx
  have hd₁ : t-(t-d) = d := by ring
  have hr := hx.lag hp.geometry (by rwa [hd₁]) (by rwa [hd₁]) (M := N) (by
    apply ae_mono (dt_mono hs ht')
    filter_upwards [hw,hm.inputBound,dt_ae_closed 0 T] with r hr hu ht0
    simp only [Pi.sub_apply]
    rw [show v r - (l r - z) = force hp.geometry u r - F r + z by
      rw [← hr.2];abel]
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans ?_) _)
    rw [force,LinearIsometry.norm_map]
    exact add_le_add hu (hf (hm.stateBound _ ht0) hr.1)) hN
  simp only [Pi.sub_apply,hd₁] at hr
  have h₂ := he (t-d) ⟨hs,(sub_le_self _ hd.le).trans h₁.2⟩
  rw [dist_eq_norm] at h₂
  exact hr.mono ((mul_le_mul_of_nonneg_left
    (add_le_add_left (div_le_div_of_nonneg_right h₂.le hd.le) _)
    (mul_nonneg (nashFactor_pos g).le (fourth_nonneg _))).trans h)

theorem Steady.join_close (ha : Steady P a c) (hp : Model P)
    (hS : 0 ≤ S) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ⦃L T N C : ℝ⦄ ⦃u : Input g⦄ ⦃y z p : Path g⦄,
      NearSystem hp L (L+T) u (joinAt L y z) p S C → 1 ≤ L → N ≤ T →
      (∀ r ∈ Icc 0 L, BoundedBy (y r-a) δ ∧ dist (y r) a < η) →
      (∀ r ∈ Icc 0 N, dist (z r) a < η) →
      ∀ r ∈ Icc 0 (L+N), BoundedBy (joinAt L y z r-a) δ := by
  obtain ⟨η,hη,he⟩ := ha.lag_close hp hS hδ
  refine ⟨η,hη,?_⟩
  intro L T N C u y z p hm hL hn hy hz
  have hs (r) (hr : r ∈ Icc 0 (L+N)) : dist (joinAt L y z r) a < η := by
    rw [joinAt]
    split_ifs with h
    · exact (hy r ⟨hr.1,h⟩).2
    exact hz (r-L) ⟨by linarith only [h],by linarith only [hr.2]⟩
  intro r hr
  rcases le_total r L with h|h
  · rw [join_left (show r ∈ Icc 0 L from ⟨hr.1,h⟩)]
    exact (hy r ⟨hr.1,h⟩).1
  exact he hm (add_le_add_right hn L) hs r ⟨hL.trans h,hr.2⟩

end HeatSelection
