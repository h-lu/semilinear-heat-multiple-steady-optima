module

public import HeatProof.InteriorExtraction

/-!
# Extraction on every compact time interval of an open limit domain
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral
variable {V : Mat g} {S : Set ℝ} {X f : ℝ → E g} {s t a b r T R M : ℝ}


variable {B : Type} [MetricSpace B] {U : ℕ → ℝ → B} {u : ℝ → B}

def OnIntervals (S : Set ℝ) (U : ℕ → ℝ → B) (u : ℝ → B) :=
  ∀ ⦃a b⦄, a ≤ b → Icc a b ⊆ S → TendstoUniformlyOn U u atTop (Icc a b)

theorem OnIntervals.pointwise (h : OnIntervals S U u) (ht : t ∈ S) :
    Tendsto (fun n => U n t) atTop (𝓝 (u t)) :=
  (h (le_refl t) (by simpa)).tendsto_at (left_mem_Icc.mpr le_rfl)

theorem OnIntervals.subseq (h : OnIntervals S U u) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) : OnIntervals S (U ∘ σ) u := fun _ _ hab hi =>
  Metric.tendstoUniformlyOn_iff.mpr fun _ hε =>
    hσ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (h hab hi) _ hε)

theorem extract_intervals [CompleteSpace B] [Nonempty B] (S : Set ℝ)
    (J : ℕ → Set ℝ) (hj : ∀ a b, a ≤ b → Icc a b ⊆ S → ∃ n, Icc a b ⊆ J n)
    (h : ∀ n (σ : ℕ → ℕ), StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∃ z, TendstoUniformlyOn (U ∘ (σ ∘ τ)) z atTop (J n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ z, OnIntervals S (U ∘ σ) z := by
  obtain ⟨σ,hσ,hs⟩ := extract_windows h
  have hh {a b} (hab : a ≤ b) (hi : Icc a b ⊆ S) :
      UniformCauchySeqOn (U ∘ σ) atTop (Icc a b) := by
    obtain ⟨n,hn⟩ := hj _ _ hab hi
    exact ((hs n).choose_spec.mono hn).uniformCauchySeqOn
  have hx (r : ℝ) : ∃ y, r ∈ S → Tendsto (fun n => U (σ n) r) atTop (𝓝 y) := by
    by_cases hr : r ∈ S
    · obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete
        ((hh (le_refl r) (by simpa)).cauchySeq (left_mem_Icc.mpr le_rfl))
      exact ⟨y,fun _ => hy⟩
    exact ⟨Classical.arbitrary B,fun h => (hr h).elim⟩
  choose z hz using hx
  exact ⟨σ,hσ,z,fun _ _ hab hi => (hh hab hi).tendstoUniformlyOn_of_tendsto
    (fun r hr => hz r (hi hr))⟩

variable {Z W : ℕ → ℝ → E g}

def CompactBound (S : Set ℝ) (Z W : ℕ → ℝ → E g) :=
  ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ S → ∃ R M : ℝ, ∀ᶠ n in atTop,
    Arc 0 (Icc a b) (Z n) (W n) ∧
    (∀ r ∈ Icc a b, ‖Z n r‖ ≤ R) ∧ (∀ r ∈ Icc a b, ‖W n r‖ ≤ M)

theorem CompactBound.extract (h : CompactBound S Z W) (hg : Allowed g)
    (ha : a < s) (ht : t < b) (hst : s ≤ t) (hi : Icc a b ⊆ S)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ z,
      TendstoUniformlyOn (Z ∘ (σ ∘ τ)) z atTop (Icc s t) := by
  obtain ⟨R,M,hh⟩ := h (ha.le.trans (hst.trans ht.le)) hi
  obtain ⟨i,hh⟩ := eventually_atTop.1 (hσ.tendsto_atTop.eventually hh)
  have he n := hh (n+i) (Nat.le_add_left i n)
  obtain ⟨τ,hτ,ht⟩ := Arc.extract (U := fun n => Z (σ (n+i))) (W := fun n => W (σ (n+i)))
    hg ha ht hst (fun n => (he n).1) (fun n => (he n).2.1) (fun n => (he n).2.2)
  exact ⟨_,hτ.add_const i,ht⟩

theorem CompactBound.entire (h : CompactBound univ Z W) (hg : Allowed g) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ z, OnIntervals univ (Z ∘ σ) z := by
  refine extract_intervals _ (fun n => Icc (-(n:ℝ)) n) ?_ (fun n =>
    h.extract hg (sub_lt_self _ zero_lt_one) (lt_add_one _)
      (neg_le_self (Nat.cast_nonneg _)) (subset_univ _))
  intro a b _ _
  obtain ⟨n,hn⟩ := exists_nat_ge (max (-a) b)
  exact ⟨n,Icc_subset_Icc (neg_le.mp (le_max_left _ _ |>.trans hn)) ((le_max_right _ _).trans hn)⟩

end Spectral
end HeatSelection.Switch
