module

public import HeatProof.TubeDecay

/-!
# Upgrading Hilbert closeness to a stationary state by a fixed short lag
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

theorem Model.reaction_size (hp : Model P) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ⦃x F : H g⦄, BoundedBy x R → Reaction P x F → ‖F‖ ≤ M := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hp.smooth.continuous.continuousOn
  refine ⟨|K| * ‖ones g‖,by positivity,?_⟩
  intro x F hx hf
  have hh : BoundedBy F |K| := by
    filter_upwards [hx,hf] with ξ h₁ h₂
    rw [h₂]
    exact (hK _ (abs_le.mp h₁)).trans (le_abs_self _)
  exact hh.norm_le

theorem lag_small (g : Geometry) (R : ℝ) (hδ : 0 < δ) :
    ∃ d η : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < η ∧
      nashFactor g * fourth d * (η/d+10*R) ≤ δ := by
  have hl : Tendsto (fun r => nashFactor g * fourth r * (1+10*R)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [show fourth 0 = 0 by simp [fourth],mul_zero,zero_mul] using
      ((((fourth_continuous.tendsto 0).const_mul (nashFactor g)).mul_const (1+10*R)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  have hu : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ d < 1 ∧
      nashFactor g * fourth d * (1+10*R) < δ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      hl.eventually_lt_const hδ] with d hd hd' h using ⟨hd,hd',h⟩
  obtain ⟨d,hd,hd',he⟩ := hu.exists
  refine ⟨d,d,hd,hd'.le,hd,?_⟩
  rw [div_self hd.ne']
  exact he.le

theorem Triple.near (ht : Triple P a c b) (hp : Model P) (hS : 0 ≤ S) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ⦃s T : ℝ⦄ ⦃y p : Path g⦄,
      Motion hp s T y p → (∀ t ∈ Icc s T, BoundedBy (y t) S) →
      (∀ t ∈ Icc s T, BoundedBy (p t) S) →
      (∀ t ∈ Icc s T, dist (y t) a < η) → ∀ t ∈ Icc (s+1) T, BoundedBy (y t-a) δ := by
  obtain ⟨z,J,hz,_,_⟩ := (steady_iff_drift hp.geometry).mp ht.1.1
  obtain ⟨M,hM,hf⟩ := hp.reaction_size S
  let N := S*‖ones g‖+M+‖z‖
  have hN : 0 ≤ N := by unfold N;positivity
  obtain ⟨d,η,hd,hd',hη,h⟩ := lag_small g N hδ
  refine ⟨η,hη,?_⟩
  intro s T y p hm hy hp' he t h₁
  obtain ⟨v,l,F,hv,hw⟩ := hm.forward
  have hs : s ≤ t-d := by linarith only [h₁.1,hd']
  have ht' := h₁.2
  have hx := (hv.sub (hz.frozen s T)).restrict hs ht'
  rw [sub_zero] at hx
  have hd₁ : t-(t-d) = d := by ring
  have hr := hx.lag hp.geometry (by rwa [hd₁]) (by rwa [hd₁]) (M := N) (by
    filter_upwards [ae_mono (dt_mono hs ht') hw,
      ae_mono (dt_mono hs ht') (dt_ae_closed s T)] with r hr hs'
    simp only [Pi.sub_apply]
    rw [show v r - (l r - z) = -feedbackMap hp.geometry (p r) - F r + z by
      rw [← hr.2];abel]
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans ?_) _)
    rw [norm_neg]
    exact add_le_add ((feedbackMap_bound _ _).trans (hp' _ hs').norm_le) (hf (hy _ hs') hr.1)) hN
  simp only [Pi.sub_apply,hd₁] at hr
  have h₂ := he (t-d) ⟨hs,(sub_le_self _ hd.le).trans ht'⟩
  rw [dist_eq_norm] at h₂
  exact hr.mono ((mul_le_mul_of_nonneg_left
    (add_le_add_left (div_le_div_of_nonneg_right h₂.le hd.le) _)
    (mul_nonneg (nashFactor_pos g).le (fourth_nonneg _))).trans h)

end HeatSelection
