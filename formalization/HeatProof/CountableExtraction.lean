module

public import HeatProof.ShotEnvelope

/-!
# Successive restrictions and simultaneous uniform convergence on expanding intervals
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


theorem extract_windows {B : Type} [MetricSpace B] {U : ℕ → ℝ → B} {J : ℕ → Set ℝ}
    (h : ∀ n (σ : ℕ → ℕ), StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∃ z, TendstoUniformlyOn (U ∘ (σ ∘ τ)) z atTop (J n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ n, ∃ z, TendstoUniformlyOn (U ∘ σ) z atTop (J n) := by
  let Φ := {σ : ℕ → ℕ // StrictMono σ}
  choose τ ht hz using fun n (σ : Φ) => h n σ.val σ.property
  let f : ℕ → Φ := Nat.rec ⟨id,strictMono_id⟩
    (fun n σ => ⟨σ.val ∘ τ n σ,σ.property.comp (ht n σ)⟩)
  have hh (n j : ℕ) : (f (n+1)).val j = (f n).val (τ n (f n) j) := rfl
  have he (n i : ℕ) (hi : n ≤ i) (j : ℕ) : ∃ k ≥ j, (f i).val j = (f n).val k := by
    induction i, hi using Nat.le_induction generalizing j with
    | base => exact ⟨_,le_rfl,rfl⟩
    | succ i _ ih =>
      rw [hh]
      obtain ⟨k,hk,he⟩ := ih (τ i (f i) j)
      exact ⟨k,((ht i (f i)).id_le _).trans hk,he⟩
  refine ⟨fun n => (f n).val n,strictMono_nat_of_lt_succ (fun n => ?_),fun n => ?_⟩
  · rw [hh]
    exact (f n).property ((Nat.lt_succ_self _).trans_le ((ht n (f n)).id_le _))
  obtain ⟨z,hz⟩ := hz n (f n)
  refine ⟨z,Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)⟩
  obtain ⟨i,hi⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hz _ hε)
  filter_upwards [eventually_ge_atTop (n+1),eventually_ge_atTop i] with j hj hj'
  obtain ⟨k,hk,hk'⟩ := he (n+1) j hj j
  rw [Function.comp_apply,hk']
  exact hi k (hj'.trans hk)

end Spectral
end HeatSelection.Switch
