module

public import HeatProof.Regularization
public import HeatProof.WeakLp

/-!
# Strong convergence of states and weak identification of both elliptic terms
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {c : ℝ} {u v h : ℕ → H g} {a b f F : H g}

theorem Dirichlet.weak_limit (hg : Allowed g) (hd : ∀ n, Dirichlet (u n) (h n))
    (hu : WeakLimit u a) (hh : WeakLimit h b) : Dirichlet a b := by
  have hm := hh.neg.map (poisson hg)
  rw [show poisson hg ∘ (-h) = u from funext fun k => (hd k).inverse hg] at hm
  simpa only [neg_neg] using (poisson_iff hg).mp (hm.unique hu)

theorem reaction_limit (hp : Model P) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hu : Tendsto u atTop (𝓝 a)) (hv : WeakLimit v F)
    (he : ∀ n, ∀ᵐ x ∂dx g, v n x = Interpolation.approx P.f (k n) (u n x)) :
    Reaction P a F := by
  obtain ⟨σ,hσ,h⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  apply (hv.subseq hσ).ae_eq (b := P.f ∘ ⇑a)
  filter_upwards [h,ae_all_iff.mpr he] with x hx hx'
  exact (Interpolation.approx_limit hp.mono hp.smooth.continuous hp.f_zero
    (hk.comp hσ.tendsto_atTop) hx).congr (fun n => (hx' (σ n)).symm)

theorem Reaction.limit (hp : Model P) (he : ∀ n, Reaction P (u n) (v n))
    (hu : Tendsto u atTop (𝓝 a)) (hv : WeakLimit v F) : Reaction P a F := by
  obtain ⟨σ,hσ,h⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  apply (hv.subseq hσ).ae_eq (b := P.f ∘ ⇑a)
  filter_upwards [h,ae_all_iff.mpr he] with x hx hx'
  exact ((hp.smooth.continuous.tendsto _).comp hx).congr (fun n => (hx' (σ n)).symm)

theorem shifted_lap_bound (hg : Allowed g) (hc : 0 ≤ c)
    {ψ : ℝ → ℝ} {K : NNReal}
    (hs : ContDiff ℝ ∞ ψ) (hz : ψ 0 = 0) (hm : Monotone ψ) (hl : LipschitzWith K ψ)
    (ha : Dirichlet a b) (he : b = c • a + hl.compLp hz a - f) : ‖b‖ ≤ ‖f‖ := by
  have h1 := ha.energy hg
  have h2 : ⟪a,b⟫_ℝ ≤ 0 := neg_nonneg.mp ((mul_nonneg (gap_pos hg).le (sq_nonneg _)).trans h1)
  have h3 := ha.comp_nonpos hs hz hm hl
  have h4 : ‖b‖ ^ 2 ≤ -⟪f,b⟫_ℝ := by
    have h5 := congrArg (fun w => ⟪w,b⟫_ℝ) he
    simp only [real_inner_self_eq_norm_sq,inner_sub_left,inner_add_left,real_inner_smul_left] at h5
    linarith only [h5,h3,mul_nonpos_of_nonneg_of_nonpos hc h2]
  rcases (norm_nonneg b).eq_or_lt with h|h
  · rw [← h]
    exact norm_nonneg _
  apply (mul_le_mul_iff_left₀ h).mp
  rw [← sq]
  exact h4.trans ((neg_le_abs _).trans (abs_real_inner_le_norm _ _))

theorem dirichlet_weak_subseq (hg : Allowed g) (hd : ∀ n, Dirichlet (u n) (h n))
    {R : ℝ} (hb : ∀ n, ‖h n‖ ≤ R) :
    ∃ a b, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 a) ∧
      WeakLimit (h ∘ σ) b ∧ Dirichlet a b ∧ ‖b‖ ≤ R := by
  obtain ⟨a,σ,hσ,ha⟩ := dirichlet_subseq hg hd hb
  obtain ⟨b,τ,hτ,hw⟩ := weak_subseq (u := h ∘ σ) (R := R) (fun i => hb _)
  have ha' := ha.comp hτ.tendsto_atTop
  exact ⟨a,b,σ ∘ τ,hσ.comp hτ,ha',hw,Dirichlet.weak_limit hg (fun i => hd _) (weak_of_strong ha') hw,
    hw.norm_le (Eventually.of_forall fun _ => hb _)⟩

end HeatSelection
