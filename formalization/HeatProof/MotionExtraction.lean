module

public import HeatProof.MotionLimit

/-!
# Compactness for converging parameters on growing time intervals
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum.Params
variable {D : Datum g} (p : Params D) {S I : Set ℝ} {X Z : ℝ → E g} {x y : E g} {s t T K : ℝ}


def radius := 3+|p.ε|+|p.β|+|p.l| * ‖D.mulN‖

theorem radius_pos : 0 < p.radius := by unfold radius; positivity

theorem rhs_bound (x : E g) : ‖p.rhs x‖ ≤ p.radius * ‖x‖ := by
  have hf := norm_fst_le x
  have hs := norm_snd_le x
  rw [rhs_eq,Prod.norm_def]
  unfold radius
  refine max_le ((norm_sub_le _ _).trans ?_) ((norm_sub_le _ _).trans ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    have hh := mul_le_mul_of_nonneg_left ((shape_norm x.1).trans hf) (abs_nonneg p.ε)
    linarith only [hh,norm_sub_le (inside D.hg x.2) x.1,(inside_le D.hg x.2).trans hs,hf,
      norm_nonneg x,mul_nonneg (abs_nonneg p.β) (norm_nonneg x),
      mul_nonneg (mul_nonneg (abs_nonneg p.l) (norm_nonneg D.mulN)) (norm_nonneg x)]
  unfold load
  apply le_trans (add_le_add le_rfl (norm_sub_le _ _))
  apply le_trans (add_le_add le_rfl (add_le_add (norm_sub_le _ _) le_rfl))
  simp only [norm_smul,Real.norm_eq_abs]
  have hm := (D.mulN.le_opNorm (Slope x.1)).trans
    (mul_le_mul_of_nonneg_left ((Slope_norm x.1).trans hf) (norm_nonneg D.mulN))
  linarith only [hs,mul_le_mul_of_nonneg_left hm (abs_nonneg p.l),
    mul_le_mul_of_nonneg_left ((outside_norm x.1).trans hf) (abs_nonneg p.β),
    mul_le_mul_of_nonneg_left ((multSlope_norm x.1 x.2).trans hs) (abs_nonneg p.ε),
    norm_nonneg x]

variable {p} {q : ℕ → Params D} {U : ℕ → ℝ → E g}

theorem radius_limit (hq : Tendsto (fun n => (q n).data) atTop (𝓝 p.data)) :
    Tendsto (fun n => (q n).radius) atTop (𝓝 p.radius) := by
  unfold data at hq
  have he := hq.fst_nhds.abs
  have hb := hq.snd_nhds.fst_nhds.abs
  have hl := hq.snd_nhds.snd_nhds.abs
  exact ((tendsto_const_nhds (x := (3:ℝ)) |>.add he).add hb).add
    (hl.mul_const ‖D.mulN‖)

def Exhaust (S : Set ℝ) (q : ℕ → Params D) (U : ℕ → ℝ → E g) :=
  ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ S → ∃ R : ℝ, ∀ᶠ n in atTop,
    (q n).Motion (Icc a b) (U n) ∧ (∀ r ∈ Icc a b, ‖U n r‖ ≤ R)

namespace Exhaust
variable (h : Exhaust S q U)
include h

theorem subseq {σ : ℕ → ℕ} (hσ : StrictMono σ) : Exhaust S (q ∘ σ) (U ∘ σ) := by
  intro a b hab hi
  obtain ⟨R,hr⟩ := h hab hi
  exact ⟨R,hσ.tendsto_atTop.eventually hr⟩

theorem compact (hq : Tendsto (fun n => (q n).data) atTop (𝓝 p.data)) :
    CompactBound S U (fun n => (q n).rhs ∘ U n) := by
  intro a b hab hi
  obtain ⟨R,hr⟩ := h hab hi
  refine ⟨R,(p.radius+1)*R,?_⟩
  filter_upwards [hr,(radius_limit hq).eventually_lt_const (lt_add_one _)] with n hn hm
  exact ⟨hn.1.arc,hn.2,fun r hh => ((q n).rhs_bound _).trans (mul_le_mul hm.le
    (hn.2 _ hh) (norm_nonneg _) (by linarith only [p.radius_pos]))⟩

omit h in
theorem limit (h : Exhaust univ q U)
    (hq : Tendsto (fun n => (q n).data) atTop (𝓝 p.data)) (hl : OnIntervals univ U X) :
    p.Motion univ X := by
  apply Arc.of_windows
  intro r
  by_cases hr : -r ≤ r
  · exact (Motion.limit hq isCompact_Icc
      ((h hr (subset_univ _)).choose_spec.mono fun _ he => he.1) (hl hr (subset_univ _))).arc
  rw [Icc_eq_empty_of_lt (not_le.mp hr)]
  exact ⟨continuousOn_empty _,continuousOn_empty _,fun _ _ hi ha =>
    (notMem_empty _ (hi (left_mem_Icc.mpr ha))).elim⟩

omit h in
theorem entire (h : Exhaust univ q U)
    (hq : Tendsto (fun n => (q n).data) atTop (𝓝 p.data)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ X, p.Motion univ X ∧ OnIntervals univ (U ∘ σ) X := by
  obtain ⟨σ,hσ,X,hl⟩ := (h.compact hq).entire D.hg
  exact ⟨σ,hσ,X,(h.subseq hσ).limit (hq.comp hσ.tendsto_atTop) hl,hl⟩

end Exhaust

end Datum.Params
end HeatSelection.Switch
