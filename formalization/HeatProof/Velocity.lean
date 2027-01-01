module

public import HeatProof.SmoothingBound

/-!
# Quantitative time regularity, including the zero-initial-data endpoint
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {M : ℝ}

/-- The same balance, now retaining the velocity so it can be estimated. -/
def StrongEquation (P : Problem g) (s T : ℝ) (y W v : Path g) : Prop :=
  ∃ h F, Derivatives s T y v h ∧ MemLp F 2 (dt s T) ∧
    ∀ᵐ t ∂dt s T, Reaction P (y t) (F t) ∧ v t - h t + F t = W t

theorem StrongEquation.primitive (hy : StrongEquation P s T y W v) : Primitive s T y v := by
  obtain ⟨_,_,hd,_⟩ := hy
  exact hd.primitive

theorem StrongEquation.mem (hy : StrongEquation P s T y W v) : MemLp v 2 (dt s T) := by
  obtain ⟨_,_,hd,_⟩ := hy
  exact hd.1

theorem StrongEquation.of_drift (hp : Model P) (hs : s ≤ T) (hW : MemLp W 2 (dt s T))
    (hv : MemLp v 2 (dt s T)) (hy : Primitive s T y v)
    (hd : ∀ᵐ r ∂dt s T, Drift P (y r) (W r - v r)) : StrongEquation P s T y W v := by
  obtain ⟨h,F,hh,hF,he⟩ := drift_split hp
    ((hy.continuous hs).aestronglyMeasurable measurableSet_Icc) (hW.sub hv) hd
  refine ⟨h,F,⟨hv,hh,hy.2,he.mono fun _ h => h.1⟩,hF,?_⟩
  filter_upwards [he] with r hr
  exact ⟨hr.2.1, (show v r-h r+F r = F r-h r+v r by abel).trans
    (sub_eq_iff_eq_add.mp hr.2.2).symm⟩

theorem StrongEquation.translate (he : StrongEquation P (a+s) (a+T) y W v) :
    StrongEquation P s T (offset a y) (offset a W) (offset a v) := by
  obtain ⟨w,F,hv,hF,hb⟩ := he
  have hm := dt_offset a s T
  exact ⟨offset a w,offset a F,
    ⟨hv.1.comp_measurePreserving hm,hv.2.1.comp_measurePreserving hm,hv.primitive.offset.2,
      hm.quasiMeasurePreserving.ae hv.2.2.2⟩,hF.comp_measurePreserving hm,
    hm.quasiMeasurePreserving.ae hb⟩

theorem velocity_limit {hp : Model P} {q : ℕ → ℝ} {he : ∀ k, 0 < q k} {Y : ℕ → Path g}
    (hY : ∀ k, RegularPath hp (he k) T x W (Y k)) (hq : Tendsto q atTop (𝓝 0))
    (hs : 0 ≤ s) (ht : s ≤ T) (hy : ContinuousOn y (Icc 0 T))
    (hl : TendstoUniformlyOn Y y atTop (Icc 0 T))
    (hM : ∀ k, (∫ r, ‖velocity hp (he k) W (Y k) r‖^2 ∂dt s T) ≤ M) :
    ∃ v, StrongEquation P s T y W v ∧ (∫ r, ‖v r‖^2 ∂dt s T) ≤ M := by
  have hμ := dt_mono hs (le_refl T)
  have hi := Icc_subset_Icc hs (le_refl T)
  have hm (n : ℕ) := (hY n).rate.mono_measure hμ
  let V (n : ℕ) := (hm n).toLp _
  have hb (n : ℕ) : ‖V n‖ ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_sq_toLp]
    exact hM n
  obtain ⟨v,σ,hσ,hv⟩ := weak_subseq hb
  have hW := (hY 0).forcing.mono_measure hμ
  let B := hW.toLp W
  let U (n : ℕ) := (dt_memLp ((hY n).continuous.mono hi) 2).toLp (Y n)
  let Z (n : ℕ) := U (σ n) - q (σ n) • (B - V (σ n))
  let hy' := dt_memLp (hy.mono hi) 2
  have hB := (weak_of_strong (tendsto_const_nhds (x := B))).sub hv
  have hZ : Tendsto Z atTop (𝓝 (hy'.toLp y)) := by
    have hu : Tendsto U atTop (𝓝 (hy'.toLp y)) :=
      uniform_time_limit _ _ (hl.mono hi)
    have h := (hu.comp hσ.tendsto_atTop).sub (weak_smul_zero hB (hq.comp hσ.tendsto_atTop))
    rw [sub_zero] at h
    exact h
  have hd : ∀ n, ∀ᵐ t ∂dt s T, Drift P (Z n t) ((B-V (σ n)) t) := by
    intro n
    filter_upwards [Lp.coeFn_sub (U (σ n)) (q (σ n) • (B - V (σ n))),
      Lp.coeFn_smul (q (σ n)) (B - V (σ n)),Lp.coeFn_sub B (V (σ n)),hW.coeFn_toLp,
      (hm (σ n)).coeFn_toLp,(dt_memLp ((hY (σ n)).continuous.mono hi) 2).coeFn_toLp]
      with r h1 h2 h3 h4 h5 h6
    have he' : B r - V (σ n) r = yosida hp (he (σ n)) (Y (σ n) r) := by
      rw [h4,h5,velocity,Pi.sub_apply,sub_sub_cancel];rfl
    simp only [Z,h1,Pi.sub_apply,h2,Pi.smul_apply,h3,he',U,h6]
    rw [show Y (σ n) r - q (σ n) • yosida hp (he (σ n)) (Y (σ n) r) =
      resolve hp (he (σ n)) (Y (σ n) r) from sub_eq_iff_eq_add.mpr (resolve_add _ _ _).symm]
    exact resolve_graph _ _ _
  have hdl := drift_lift_limit hp hd hZ hB
  have hp' : Primitive s T y v := primitive_limit hv
    (fun _ hr => (uniform_subseq hl hσ).tendsto_at (hi hr))
    (fun n => ((hY (σ n)).primitive.restrict hs le_rfl).congr (hm _).coeFn_toLp.symm)
  refine ⟨v,StrongEquation.of_drift hp ht hW (Lp.memLp v) hp' ?_,?_⟩
  · filter_upwards [hdl,hy'.coeFn_toLp,Lp.coeFn_sub B v,hW.coeFn_toLp] with r hh h₁ h₂ h₃
    change Drift P (hy'.toLp y r) ((B-v) r) at hh
    rwa [h₁,h₂,Pi.sub_apply,show B r = _ from h₃] at hh
  · have hh := hv.norm_le (Eventually.of_forall fun _ => hb _)
    have hm₀ := (integral_nonneg (fun _ => sq_nonneg _)).trans (hM 0)
    rw [← norm_sq_L2]
    simpa only [Real.sq_sqrt hm₀] using pow_le_pow_left₀ (norm_nonneg _) hh 2

end HeatSelection
