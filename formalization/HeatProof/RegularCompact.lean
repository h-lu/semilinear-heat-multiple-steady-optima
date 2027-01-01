module

public import HeatProof.EquiTime

/-!
# Uniform compactness of regularized trajectories with bounded work
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {hp : Model P} {T M : ℝ} {x : H g}
    {q : ℕ → ℝ} {he : ∀ k, 0 < q k} {W y : ℕ → Path g}

def gradientBall (g : Geometry) (R : ℝ) :=
  {a : H g | ∃ G, ZeroTrace a G ∧ ∀ i, ‖G i‖ ≤ R}

theorem gradientBall_compact (hg : Allowed g) (R : ℝ) :
    IsCompact (closure (gradientBall g R)) := by
  apply compact_closure_of_subseq
  intro u hu
  choose G hG hb using hu
  exact rellich_subseq hg hG hb

theorem resolve_in_gradientBall (hp : Model P) {ε : ℝ} (he : 0 < ε)
    {a : H g} {R : ℝ} (h : envelope hp he a ≤ R) :
    resolve hp he a ∈ gradientBall g (Real.sqrt (2*R)) := by
  obtain ⟨G,hg,hb⟩ := envelope_gradient hp he a
  refine ⟨G,hg,fun i => Real.le_sqrt_of_sq_le ?_⟩
  have hi : ‖G i‖ ^ 2 ≤ ∑ j, ‖G j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖G j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith only [hi,h,hb,mul_nonneg he.le (sq_nonneg ‖yosida hp he a‖)]

theorem resolve_close (hp : Model P) (he : ∀ k, 0 < q k)
    (hq : Tendsto q atTop (𝓝 0)) {a : ℕ → H g}
    (h : ∀ k, envelope hp (he k) (a k) ≤ M) :
    Tendsto (fun k => a k - resolve hp (he k) (a k)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hr : Tendsto (fun k => Real.sqrt (2*q k*M)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,Real.sqrt_zero] using (((hq.const_mul 2).mul_const M).sqrt)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => Real.le_sqrt_of_sq_le
    ((resolve_error hp (he k) _).trans (mul_le_mul_of_nonneg_left (h k)
    (mul_pos two_pos (he k)).le))) hr

theorem regular_pointwise_compact (hy : ∀ k, RegularPath hp (he k) T x (W k) (y k))
    (h1 : ∀ k, q k ≤ 1) (hq : Tendsto q atTop (𝓝 0))
    (hb : ∀ k, (∫ r, ‖W k r‖ ^ 2 ∂dt 0 T) ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∃ K, IsCompact K ∧ ∀ n, y n t ∈ K := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    exact ⟨{x},isCompact_singleton,fun n => (hy n).initial⟩
  have hE (k : ℕ) := (hy k).energy_le (h1 k) (hb k) h ht.2
  have hc := (resolve_close hp he hq hE).cauchySeq.totallyBounded_range.closure.isCompact_of_isClosed isClosed_closure
  have hd := gradientBall_compact hp.geometry (Real.sqrt (2*smoothBound g x M t))
  refine ⟨_,(hd.prod hc).image (continuous_fst.add continuous_snd),fun n => ?_⟩
  exact ⟨(resolve hp (he n) (y n t),y n t - resolve hp (he n) (y n t)),
    ⟨subset_closure (resolve_in_gradientBall hp (he n) (hE n)),subset_closure (mem_range_self n)⟩,
    add_sub_cancel _ _⟩

theorem regular_compact (hy : ∀ k, RegularPath hp (he k) T x (W k) (y k))
    (h1 : ∀ k, q k ≤ 1) (hq : Tendsto q atTop (𝓝 0))
    (hb : ∀ k, (∫ r, ‖W k r‖ ^ 2 ∂dt 0 T) ≤ M) :
    ∃ z : Path g, ContinuousOn z (Icc 0 T) ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (y ∘ σ) z atTop (Icc 0 T) := by
  refine path_subseq (hy 0).nonneg y (fun k => (hy k).continuous) ?_
    (regular_pointwise_compact hy h1 hq hb)
  intro η hη
  obtain ⟨δ,hδ,hd⟩ := regular_modulus hp x M hη
  exact ⟨δ,hδ,fun _ hs _ ht hst n => hd (hy n) (hb n) hs ht hst⟩

end HeatSelection
