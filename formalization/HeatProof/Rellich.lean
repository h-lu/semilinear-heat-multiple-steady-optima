module

public import HeatProof.TestCompact
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compactness for zero-trace functions, and for the Dirichlet inverse
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {u h : ℕ → H g} {G : ℕ → Gradient g} {R : ℝ}

theorem rellich_subseq (hg : Allowed g) (hu : ∀ k, ZeroTrace (u k) (G k))
    (hb : ∀ k i, ‖G k i‖ ≤ R) :
    ∃ a, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 a) := by
  let δ k := 1 / ((k:ℕ) + 1:ℝ)
  have hd (k : ℕ) : δ k ∈ Ioc 0 1 := by
    unfold δ
    exact ⟨by positivity,div_le_self zero_le_one (by simp)⟩
  have hp (k : ℕ) : ∃ φ, ∃ h : Test (domain g) φ,
      dist (firstPair φ h.1) (u k,G k) < δ k := by
    have he : (u k,G k) ∈ closure (testPairs g : Set (H g × Gradient g)) :=
      trace_iff.mp (hu k)
    obtain ⟨_,⟨φ,hφ,rfl⟩,hl⟩ := Metric.mem_closure_iff.mp he (δ k) (hd k).1
    exact ⟨φ,hφ,(dist_comm _ _).trans_lt hl⟩
  choose φ hφ hc using hp
  let v := fun k => field (φ k) (hφ k).1.continuous
  let A := fun k => (firstPair (φ k) (hφ k).1).2
  have hv (k : ℕ) : dist (v k) (u k) < δ k := by
    exact (le_max_left _ (dist (A k) (G k))).trans_lt ((Prod.dist_eq).symm.trans_lt (hc k))
  have hA (k : ℕ) (i : Fin g.n) : ‖A k i‖ ≤ R + 1 := by
    have he : dist (A k) (G k) < δ k :=
      (le_max_right (dist (v k) (u k)) _).trans_lt (Prod.dist_eq.symm.trans_lt (hc k))
    have ht := (dist_le_pi_dist (A k) (G k) i).trans (he.le.trans (hd k).2)
    rw [← dist_zero_right]
    exact (dist_triangle _ (G k i) _).trans (by rw [dist_zero_right,add_comm];gcongr; exact hb _ _)
  have hh (k : ℕ) : gradSize (A k) ≤ ∑ _i : Fin g.n, (R + 1) :=
    Finset.sum_le_sum fun i _ => hA k i
  have hvb (k : ℕ) : ‖v k‖ ≤ 2 * g.R * R + 1 := by
    let i : Fin g.n := ⟨0,hg.1⟩
    have he := ((hu k).poincare hg i).trans
      (mul_le_mul_of_nonneg_left (hb k i) (mul_pos (by norm_num) hg.outer_pos).le)
    rw [← dist_zero_right]
    apply (dist_triangle _ (u k) _).trans
    rw [dist_zero_right,add_comm]
    exact add_le_add he ((hv k).le.trans (hd k).2)
  obtain ⟨a,σ,hσ,ha⟩ := weak_subseq hvb
  have hk := test_cauchy (φ := φ ∘ σ) (fun n => hφ (σ n)) (fun n => hvb (σ n))
    (fun n => hh (σ n)) ha
  obtain ⟨b,hl⟩ := cauchySeq_tendsto_of_complete hk
  refine ⟨b,σ,hσ,hl.congr_dist ?_⟩
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hv (σ n)).le) (hδ.comp hσ.tendsto_atTop)

theorem dirichlet_subseq (hg : Allowed g) (hu : ∀ k, Dirichlet (u k) (h k))
    (hb : ∀ k, ‖h k‖ ≤ R) :
    ∃ a, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 a) := by
  choose G D hj using hu
  change ∀ k, Jet (u k) (G k) (D k) (h k) at hj
  apply rellich_subseq hg (G := G) (R := 2*g.R*R) (fun k => (hj k).1)
  exact fun k i => ((hj k).gradient_bound hg i).trans
    (mul_le_mul_of_nonneg_left (hb k) (mul_pos (by norm_num) hg.outer_pos).le)

theorem poisson_image_compact (hg : Allowed g) (R : ℝ) :
    IsCompact (poisson hg '' Metric.closedBall 0 R) := by
  rw [isCompact_iff_isSeqCompact]
  intro u hu
  choose h hb he using hu
  have hh (k : ℕ) : ‖h k‖ ≤ R := mem_closedBall_zero_iff.mp (hb k)
  obtain ⟨f,σ,hσ,hf⟩ := weak_subseq hh
  have hD (k : ℕ) : Dirichlet (u k) (-h k) := (poisson_iff hg).mp (he k)
  obtain ⟨a,τ,hτ,ha⟩ := dirichlet_subseq hg (u := u ∘ σ) (h := fun n => -(h (σ n)))
    (fun n => hD (σ n)) (R := R) (by intro n; rw [norm_neg];exact hh _)
  have hf' := (hf.subseq hτ).map (poisson hg)
  have he' : poisson hg ∘ (h ∘ σ) ∘ τ = (u ∘ σ) ∘ τ := funext fun n => he _
  rw [he'] at hf'
  exact ⟨a,⟨f,mem_closedBall_zero_iff.mpr (hf.norm_le (Eventually.of_forall fun _ => hh _)),
    hf'.unique (weak_of_strong ha)⟩, σ ∘ τ,hσ.comp hτ,ha⟩

theorem poisson_compact (hg : Allowed g) : IsCompactOperator (poisson hg) :=
  (isCompactOperator_iff_image_closedBall_subset_compact (poisson hg).toLinearMap
    zero_lt_one).mpr ⟨_,poisson_image_compact hg 1,Subset.rfl⟩

end HeatSelection
