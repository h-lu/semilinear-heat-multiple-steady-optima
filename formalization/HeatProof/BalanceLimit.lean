module

public import HeatProof.ReactionField

/-!
# Recovery of all three terms in the heat equation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {s T : ℝ} {y W v : Path g}

theorem drift_split (hp : Model P) (hy : AEStronglyMeasurable y (dt s T))
    (hW : MemLp W 2 (dt s T)) (hd : ∀ᵐ r ∂dt s T, Drift P (y r) (W r)) :
    ∃ h F : Path g, MemLp h 2 (dt s T) ∧ MemLp F 2 (dt s T) ∧
      ∀ᵐ r ∂dt s T, Dirichlet (y r) (h r) ∧ Reaction P (y r) (F r) ∧ W r = F r-h r := by
  classical
  have H (r : ℝ) : ∃ F, Drift P (y r) (W r) →
      Dirichlet (y r) (F-W r) ∧ Reaction P (y r) F ∧ ‖F‖ ≤ 2*‖W r‖ := by
    by_cases h : Drift P (y r) (W r)
    · obtain ⟨a,F,ha,hF,he,_,hl⟩ := h.parts hp
      exact ⟨F,fun _ => ⟨by rw [he,sub_sub_cancel];exact ha,hF,hl⟩⟩
    · exact ⟨0,fun he => (h he).elim⟩
  choose F hF using H
  have hfm : AEStronglyMeasurable F (dt s T) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (clipped_continuous hp n).comp_aestronglyMeasurable hy) ?_
    filter_upwards [hd] with r hr using (hF r hr).2.1.clipped_limit hp
  have hm : MemLp F 2 (dt s T) := by
    apply (hW.const_smul (2:ℝ)).of_le hfm
    filter_upwards [hd] with r hr
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos two_pos]
    exact (hF r hr).2.2
  refine ⟨F-W,F,hm.sub hW,hm,?_⟩
  filter_upwards [hd] with r hr
  exact ⟨(hF r hr).1,(hF r hr).2.1,(sub_sub_cancel _ _).symm⟩

theorem Balance.of_drift (hp : Model P) (hs : s ≤ T) (hW : MemLp W 2 (dt s T))
    (hv : MemLp v 2 (dt s T)) (hy : Primitive s T y v)
    (hd : ∀ᵐ r ∂dt s T, Drift P (y r) (W r - v r)) : Balance P s T y W := by
  obtain ⟨h,F,hh,hF,he⟩ := drift_split hp
    ((hy.continuous hs).aestronglyMeasurable measurableSet_Icc) (hW.sub hv) hd
  refine ⟨v,h,F,⟨hv,hh,hy.2,he.mono fun _ h => h.1⟩,hF,?_⟩
  filter_upwards [he] with r hr
  refine ⟨hr.2.1,?_⟩
  have h1 : W r - v r = F r - h r := hr.2.2
  exact (show v r - h r + F r = (F r-h r)+v r by abel).trans (sub_eq_iff_eq_add.mp h1).symm

theorem Primitive.congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y V U : ℝ → E} (hy : Primitive s T Y V) (he : V =ᵐ[dt s T] U) :
    Primitive s T Y U := by
  refine ⟨hy.1.congr he,fun t ht => ?_⟩
  exact (hy.2 t ht).trans (congrArg (Y s + ·) (integral_congr_ae
    (ae_mono (dt_mono le_rfl ht.2) he)))

theorem balance_from_limits (hp : Model P) (hs : s ≤ T)
    (hW : MemLp W 2 (dt s T))
    {Y : ℕ → Path g} {Z V B : ℕ → L2time s T (H g)} {v : L2time s T (H g)}
    (hy : ContinuousOn y (Icc s T))
    (hu : ∀ t ∈ Icc s T, Tendsto (fun n => Y n t) atTop (𝓝 (y t)))
    (hz : Tendsto Z atTop (𝓝 ((dt_memLp hy 2).toLp y)))
    (hv : WeakLimit V v) (hb : WeakLimit B (hW.toLp W))
    (hy' : ∀ n, Primitive s T (Y n) (V n))
    (hd : ∀ n, ∀ᵐ t ∂dt s T, Drift P (Z n t) (B n t - V n t)) :
    Balance P s T y W := by
  refine Balance.of_drift hp hs hW (Lp.memLp v) (primitive_limit hv hu hy') ?_
  have h : ∀ n, ∀ᵐ t ∂dt s T, Drift P (Z n t) ((B-V) n t) := by
    intro n
    filter_upwards [hd n,Lp.coeFn_sub (B n) (V n)] with t ht he
    simp only [Pi.sub_apply,he]
    exact ht
  have H := drift_lift_limit hp h hz (hb.sub hv)
  filter_upwards [H,(dt_memLp hy 2).coeFn_toLp,Lp.coeFn_sub (hW.toLp W) v,hW.coeFn_toLp]
    with t h1 h2 h3 h4
  rwa [h2,h3,Pi.sub_apply,h4] at h1

end HeatSelection
