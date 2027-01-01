module

public import HeatProof.BallValues

/-!
# Dirichlet graph convergence implies uniform convergence on the closed ball
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


variable {x y : H g} {X Y : ℕ → H g} {F : ℕ → Space g → ℝ}

theorem uniform_values (hg : Allowed g) (hD : ∀ n, Dirichlet (X n) (Y n))
    (hF : ∀ n, Values (X n) (F n))
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) :
    UniformCauchySeqOn F atTop (closure (domain g)) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro δ hd
  have hc := nashFactor_pos g
  have hδ : 0 < δ/(11*nashFactor g) := by positivity
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq _ hδ
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq _ hδ
  refine ⟨max M N,fun m hm n hn z hz => ?_⟩
  have h₁ := hM m (le_of_max_le_left hm) n (le_of_max_le_left hn)
  have h₂ := hN m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at h₁ h₂
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (((hF m).sub (hF n)).bound
    (graph_uniform hg ((hD m).sub (hD n))) (by positivity) z hz) (by linarith only [h₁,h₂])

theorem values_limit (hx : Tendsto X atTop (𝓝 x)) (hF : ∀ n, Values (X n) (F n))
    (hc : UniformCauchySeqOn F atTop (closure (domain g))) :
    ∃ f, Values x f := by
  have h (z : Space g) : ∃ a, z ∈ closure (domain g) →
      Tendsto (fun n => F n z) atTop (𝓝 a) := by
    by_cases hz : z ∈ closure (domain g)
    · obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (hc.cauchy_map hz)
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun h => (hz h).elim⟩
  choose f hf using h
  have hu := hc.tendstoUniformlyOn_of_tendsto hf
  refine ⟨f,hu.continuousOn (Eventually.frequently (Eventually.of_forall fun n => (hF n).cont)),
    ?_,?_⟩
  · obtain ⟨σ,hσ,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
    filter_upwards [dx_ae g,h₁,ae_all_iff.mpr fun n => (hF n).ae] with z hz h₁ h₂
    apply tendsto_nhds_unique ((hf z (subset_closure hz)).comp hσ.tendsto_atTop)
    exact h₁.congr' (Eventually.of_forall fun n => (h₂ (σ n)).symm)
  · intro z hz
    apply tendsto_nhds_unique (hf z (frontier_subset_closure hz))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hF n).wall z hz).symm)

theorem graph_values (hg : Allowed g) (hd : Dirichlet x y) : ∃ f, Values x f := by
  refine (Carleman.dirichlet_induction hg
    (Q := fun x y => Dirichlet x y ∧ ∃ f, Values x f)
    (fun φ hφ => ⟨wall_dirichlet hg hφ,_,values_smooth hg hφ⟩) ?_ hd).2
  intro X Y x y h hx hy
  choose F hF using fun n => (h n).2
  exact ⟨Dirichlet.limit hg (fun n => (h n).1) hx hy,
    values_limit hx hF (uniform_values hg (fun n => (h n).1) hF hx hy)⟩

end HeatSelection.Switch
