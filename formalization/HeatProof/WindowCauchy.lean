module

public import HeatProof.FastWindows

/-!
# Local uniform convergence of the periodic approximations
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

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}

namespace Decay
variable (d : Decay D) {δ M K : ℝ}


theorem cauchy {U : ℕ → ℝ → E g} (hδ : 0 ≤ δ) (hz : δ ≤ d.k) (hM : 0 ≤ M)
    (h : ∀ n : ℕ, Arc D.ref (Icc (-(n+1:ℝ)) (n+1)) (U n) f)
    (ho : ∀ n : ℕ, FastOn D (Icc (-(n+1:ℝ)) (n+1)) (U n))
    (hb : ∀ (n : ℕ) r, |r| ≤ (n+1:ℝ) → ‖U n r‖ ≤ M*Real.exp (δ*|r|)) (s : ℝ) :
    UniformCauchySeqOn U atTop (Icc (-s) s) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨j,hj,hl⟩ := ((hn.eventually (eventually_ge_atTop s)).and
    (((d.vanish (2*M) δ s).comp hn).eventually_lt_const he)).exists
  refine ⟨j,?_⟩
  intro m hm n hk t ht
  have hi {i : ℕ} (hh : j ≤ i) : Icc (-(j:ℝ)) j ⊆ Icc (-(i+1:ℝ)) (i+1) := by
    have he' : (j:ℝ) ≤ i+1 := (Nat.cast_le.mpr hh).trans (le_add_of_nonneg_right zero_le_one)
    exact Icc_subset_Icc (neg_le_neg he') he'
  have hu := ((h m).mono (hi hm)).sub ((h n).mono (hi hk))
  rw [sub_self] at hu
  have hv := ((ho m).mono (hi hm)).sub ((ho n).mono (hi hk))
  have he' (r : ℝ) (hr : |r| = (j:ℝ)) : ‖(U m-U n) r‖ ≤ 2*M*Real.exp (δ*j) := by
    have hh := abs_le.mp hr.le
    rw [Pi.sub_apply,← hr,two_mul,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb m r (abs_le.mpr (hi hm hh)))
      (hb n r (abs_le.mpr (hi hk hh))))
  change s ≤ (j:ℝ) at hj
  change d.C*(2*(2*M*Real.exp (δ*s)*Real.exp (-d.k*(j-s)))) < ε at hl
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hl
  change ‖(U m-U n) t‖ ≤ _
  exact d.remote (t := t) (s := s) (l := (j:ℝ)) (mul_nonneg two_pos.le hM) hz hδ hu hv
    (he' (-j) (by simp)) (he' j (by simp)) (abs_le.mpr ht) hj

end Decay

theorem windows_limit {U : ℕ → ℝ → E g}
    (h : ∀ s, UniformCauchySeqOn U atTop (Icc (-s) s)) :
    ∃ X, ∀ s, TendstoUniformlyOn U X atTop (Icc (-s) s) := by
  choose X hX using fun r => cauchySeq_tendsto_of_complete
    ((h |r|).cauchySeq (abs_le.mp (le_refl |r|)))
  exact ⟨X,fun s => (h s).tendstoUniformlyOn_of_tendsto (fun r _ => hX r)⟩

theorem Arc.of_windows (h : ∀ s, Arc V (Icc (-s) s) X f) :
    Arc V univ X f := by
  have hi (r : ℝ) : Icc (-(|r|+1)) (|r|+1) ∈ 𝓝 r :=
    Icc_mem_nhds (by linarith only [neg_le_abs r]) (by linarith only [le_abs_self r])
  refine ⟨continuousOn_univ.mpr (continuous_iff_continuousAt.mpr
    (fun r => (h _).cont.continuousAt (hi r))),continuousOn_univ.mpr
    (continuous_iff_continuousAt.mpr (fun r => (h _).force.continuousAt (hi r))),?_⟩
  intro a b _ hab
  exact (h (|a|+|b|)).eq (Icc_subset_Icc (by linarith only [neg_le_abs a,abs_nonneg b])
    (by linarith only [le_abs_self b,abs_nonneg a])) hab

end Spectral
end HeatSelection.Switch
