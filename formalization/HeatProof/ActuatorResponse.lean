module

public import HeatProof.Screened

/-!
# Compactness and positivity of the screened response
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


def transfer (hg : Allowed g) : U g →L[ℝ] H g :=
  (greenMap hg).comp (inject hg).toContinuousLinearMap

theorem transfer_graph (hg : Allowed g) (u : U g) :
    Dirichlet (transfer hg u) (transfer hg u-inject hg u) := green_graph hg _

theorem transfer_le (hg : Allowed g) (u : U g) : ‖transfer hg u‖ ≤ ‖u‖ :=
  (green_norm hg (inject hg u)).trans_eq ((inject hg).norm_map u)

theorem transfer_inner (hg : Allowed g) (u : U g) (x : H g) :
    ⟪transfer hg u,x⟫_ℝ = ⟪u,cut (du_le_dx hg) (greenMap hg x)⟫_ℝ :=
  (green_self hg _ _).trans (inject_inner hg _ _)

theorem transfer_compact (hg : Allowed g) {u : ℕ → U g} {C : ℝ}
    (hb : ∀ n, ‖u n‖ ≤ C) : ∃ v, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      WeakLimit (u ∘ σ) v ∧ Tendsto (fun n => transfer hg (u (σ n))) atTop (𝓝 (transfer hg v)) := by
  obtain ⟨v,τ,hτ,hv⟩ := weak_subseq hb
  obtain ⟨y,σ,hσ,hy⟩ := dirichlet_subseq hg (R := C+C)
    (fun n => transfer_graph hg (u (τ n))) (fun n => (norm_sub_le _ _).trans
      (add_le_add ((transfer_le hg _).trans (hb _)) (((inject hg).norm_map _).le.trans (hb _))))
  have ht := hv.subseq hσ
  exact ⟨v,τ ∘ σ,hτ.comp hσ,ht,((weak_of_strong hy).unique (ht.map (transfer hg))) ▸ hy⟩

theorem du_ne (hg : Allowed g) : NeZero (du g) := by
  refine ⟨fun he => ?_⟩
  have h : 0 < du g univ := by
    rw [du,Measure.restrict_apply_univ]
    exact Metric.measure_ball_pos volume _ hg.2.2.1
  simp [he] at h

theorem positive_input (hg : Allowed g) : ∃ u : U g, u ≠ 0 ∧ ∀ᵐ ξ ∂du g, 0 ≤ u ξ := by
  have hu := (cut_ae (du_le_dx hg) (ones g)).trans (ae_mono (du_le_dx hg) ones_ae)
  refine ⟨_,?_,hu.mono fun _ he => he.ge.trans' zero_le_one⟩
  intro he
  rw [he] at hu
  let := du_ne hg
  obtain ⟨_,h⟩ := (hu.symm.trans (Lp.coeFn_zero _ _ _)).exists
  exact one_ne_zero h

theorem transfer_pos (hg : Allowed g) {u : U g} (hp : ∀ᵐ ξ ∂du g, 0 ≤ u ξ)
    (hne : u ≠ 0) : ∀ᵐ ξ ∂dx g, 0 < transfer hg u ξ := by
  have h₁ : Positive (inject hg u) := by
    have ha : ∀ᵐ ξ ∂(dx g).restrict (actuator g), 0 ≤ u ξ := by
      rw [actuator_restrict hg]
      exact hp
    rw [ae_restrict_iff' (actuator_measurable g)] at ha
    filter_upwards [ha,inject_ae hg u] with ξ hi he
    rw [he]
    by_cases h : ξ ∈ actuator g
    · rw [indicator_of_mem h]
      exact hi h
    rw [indicator_of_notMem h]
  obtain ⟨Y,hY⟩ := graph_values hg (green_graph hg (inject hg u))
  have h₂ := green_pos hg h₁ (fun he => hne
    ((inject hg).injective (he.trans (map_zero _).symm))) hY
  filter_upwards [hY.ae,dx_ae g] with ξ he hm using (h₂ ξ hm).trans_eq he

end HeatSelection.Switch
