module

public import HeatProof.Selection

/-!
# Positive-time cuts and compactness in the uniform norm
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

theorem Optimal.shift_bound (hy : Optimal P (s+b) x u y) (hp : Model P)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    reduced P (s+t) x - reduced P (s+b) x ≤ reduced P t (y s) - reduced P b (y s) := by
  have h := hy.split_value hp ⟨hs,le_add_of_nonneg_right hb⟩
  rw [add_sub_cancel_left] at h
  have h' := (hy.1.restrict hp.geometry hs (le_add_of_nonneg_right hb)).join_value hp ht
  unfold reduced
  linarith only [h,h']

theorem Model.cut_comparison (hp : Model P) (R : ℝ) :
    ∃ K : Set (H g), IsCompact K ∧ ∀ {s t b ε : ℝ} {x : H g},
      1 ≤ s → 0 ≤ t → 0 ≤ b → ‖x‖ ≤ R →
      (∀ c ∈ K, dist (reduced P t c) (reduced P b c) ≤ ε) →
      dist (reduced P (s+t) x) (reduced P (s+b) x) ≤ ε := by
  obtain ⟨K,hK,h⟩ := hp.cut_compact R 0 one_pos
  have h₁ {s t b ε : ℝ} {x : H g} (hs : 1 ≤ s) (ht : 0 ≤ t) (hb : 0 ≤ b) (hx : ‖x‖ ≤ R)
      (hk : ∀ c ∈ K, dist (reduced P t c) (reduced P b c) ≤ ε) :
      reduced P (s+t) x - reduced P (s+b) x ≤ ε := by
    have hs' := zero_le_one.trans hs
    obtain ⟨u,y,hy,he⟩ := hp.optimal_exists (add_nonneg hs' hb) x
    have hm := hk _ (h hx hy.1 (sub_nonpos.mpr he.le) s ⟨hs,le_add_of_nonneg_right hb⟩)
    rw [Real.dist_eq] at hm
    exact (hy.shift_bound hp hs' hb ht).trans (le_trans (le_abs_self _) hm)
  refine ⟨K,hK,fun hs ht hb hx hk => ?_⟩
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨h₁ hs ht hb hx hk,h₁ hs hb ht hx (fun c hc => (dist_comm _ _).le.trans (hk c hc))⟩

theorem Model.reduced_subseq (hp : Model P) {K : Set (H g)} (hk : IsCompact K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ c ∈ K,
        dist (reduced P (σ N) c) (reduced P (σ n) c) ≤ ε := by
  let := isCompact_iff_compactSpace.mp hk
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have hx (x : K) : ‖(x:H g)‖ ≤ max R 0 := (hR _ x.property).trans (le_max_left _ _)
  obtain ⟨L,hL,hl⟩ := hp.reduced_lipschitz _ (le_max_right R 0)
  obtain ⟨C,_,hC⟩ := hp.reduced_bound (max R 0)
  let f (n : ℕ) (x : K) := reduced P n x
  have h₁ (n : ℕ) (x y : K) : dist (f n x) (f n y) ≤ L*dist x y := by
    rw [Real.dist_eq]
    exact hl (Nat.cast_nonneg _) (hx x) (hx y)
  let F : ℕ → C(K,ℝ) := fun n =>
    ⟨f n,(LipschitzWith.of_dist_le_mul (K := ⟨L,hL⟩) (h₁ n)).continuous⟩
  have he : UniformEquicontinuous (fun n => ⇑(F n)) := by
    refine Metric.uniformEquicontinuous_iff.mpr fun ε hε =>
      ⟨ε/(L+1),by positivity,fun x y hxy n => ?_⟩
    apply (h₁ n x y).trans_lt
    linarith only [(lt_div_iff₀ (by positivity : 0 < L+1)).mp hxy,dist_nonneg (x := x) (y := y)]
  obtain ⟨z,σ,hσ,ht⟩ := ascoli_subseq F he (fun x =>
    ⟨Icc (-C) C,isCompact_Icc,fun n => abs_le.mp (hC (Nat.cast_nonneg n) (hx x))⟩)
  refine ⟨σ,hσ,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp ht.cauchySeq ε hε
  refine ⟨N,fun n hn c hc => ?_⟩
  rw [dist_comm]
  exact (ContinuousMap.dist_apply_le_dist (f := (F ∘ σ) n) (g := (F ∘ σ) N)
    ⟨c,hc⟩).trans (hN n hn).le

end HeatSelection
