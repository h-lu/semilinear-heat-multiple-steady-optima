module

public import HeatProof.LinearCompact

/-!
# Compactness on a backward interval with an unspecified terminal trace
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {T s M R : ℝ} {x a : H g} {y z w : Path g}
    {X : ℕ → H g} {W Y : ℕ → Path g}
    {B : ℕ → L2time 0 T (H g)} {b : L2time 0 T (H g)}

variable {t : ℝ}

theorem uniform_sq_bound (hw : MemLp w 2 (dt 0 T)) (ht : 0 ≤ T)
    (hm : ∀ᵐ r ∂dt 0 T, ‖w r‖ ≤ M) :
    (∫ r, ‖w r‖^2 ∂dt 0 T) ≤ T*M^2 := by
  have h := integral_mono_ae (norm_sq_integrable hw) (integrable_const (M^2))
    (hm.mono fun _ hr => pow_le_pow_left₀ (norm_nonneg _) hr 2)
  rwa [integral_const,dt_univ ht,sub_zero,smul_eq_mul] at h

theorem reverse_compact_at (hg : Allowed g)
    (hy : ∀ n, LinearHeat T (Y n T) (backwards T (W n)) (backwards T (Y n)))
    (hx : ∀ n, ‖Y n T‖ ≤ R) (hm : ∀ n, ∀ᵐ r ∂dt 0 T, ‖W n r‖ ≤ M)
    (ht : 0 ≤ t) (ht' : t < T) :
    ∃ x : H g, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => Y (σ n) t) atTop (𝓝 x) := by
  have hi (n) := uniform_sq_bound (hy n).forcing (hy n).nonneg
    ((backwards_whole T).quasiMeasurePreserving.ae (hm n))
  have hh (n) := (hy n).smooth hg (hx n) (M := T*M^2/2)
    (by rw [mul_div_cancel₀ _ two_ne_zero];exact hi n) (sub_pos.mpr ht') (sub_le_self _ ht)
  simp only [backwards,sub_sub_cancel] at hh
  obtain ⟨a,_,σ,hσ,ha⟩ := (gradientBall_compact hg _).tendsto_subseq
    (x := fun n => Y n t) hh
  exact ⟨a,σ,hσ,ha⟩

theorem reverse_compact (hg : Allowed g)
    (hy : ∀ n, LinearHeat t (Y n t) (backwards t (W n)) (backwards t (Y n)))
    (hx : Tendsto (fun n => Y n t) atTop (𝓝 x))
    (hm : ∀ n, ∀ᵐ r ∂dt 0 t, ‖W n r‖ ≤ M) :
    ∃ (p : Path g) (f : L2time 0 t (H g)) (σ : ℕ → ℕ), StrictMono σ ∧
      LinearHeat t x (⇑f) (backwards t p) ∧
      TendstoUniformlyOn (Y ∘ σ) p atTop (Icc 0 t) ∧
      ∀ w : Path g, (∀ᵐ r ∂dt 0 t, Tendsto (fun n => W (σ n) r) atTop (𝓝 (w r))) →
        (∀ᵐ r ∂dt 0 t, f (t-r) = w r) := by
  let V n := (hy n).forcing.toLp _
  have hb (n) : ‖V n‖ ≤ Real.sqrt (t*M^2) := by
    apply Real.le_sqrt_of_sq_le
    unfold V
    rw [norm_sq_toLp]
    exact uniform_sq_bound (hy n).forcing (hy n).nonneg
      ((backwards_whole t).quasiMeasurePreserving.ae (hm n))
  obtain ⟨f,σ,hσ,hf⟩ := weak_subseq hb
  obtain ⟨y,hd,τ,hτ,hl⟩ := LinearHeat.weak_subseq
    (X := fun n => Y (σ n) t) (Y := fun n => backwards t (Y (σ n)))
    (W := fun n => backwards t (W (σ n))) (B := V ∘ σ) hg
    (fun _ => hy _) (hx.comp hσ.tendsto_atTop) (Lp.memLp f)
    (fun n => (hy (σ n)).forcing.coeFn_toLp) (by rwa [Lp.toLp_coeFn])
  refine ⟨backwards t y,f,σ ∘ τ,hσ.comp hτ,by rwa [backwards_invol],?_,?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl ε hε] with n hn r hr
    simpa only [Function.comp_apply,backwards,sub_sub_cancel] using
      hn (t-r) ⟨sub_nonneg.mpr hr.2,sub_le_self t hr.1⟩
  intro w hw
  have he : ⇑f =ᵐ[dt 0 t] backwards t w := by
    apply (hf.subseq hτ).ae_eq
    filter_upwards [(backwards_whole t).quasiMeasurePreserving.ae hw,
      ae_all_iff.mpr (fun k => (hy k).forcing.coeFn_toLp)] with r hr he
    exact hr.congr (fun n => (he (σ (τ n))).symm)
  filter_upwards [(backwards_whole t).quasiMeasurePreserving.ae he] with r hr
  simpa only [backwards,sub_sub_cancel] using hr

end HeatSelection
