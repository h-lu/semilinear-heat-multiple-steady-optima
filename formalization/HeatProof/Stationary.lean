module

public import HeatProof.Maximal

/-!
# Attainment and compactness of the global stationary optimum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


section Quadratic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℕ → E} {b : E} {c m : ℝ} {d : ℕ → ℝ}

theorem WeakLimit.quadratic (hu : WeakLimit u b)
    (hd : Tendsto d atTop (𝓝 c))
    (hc : Tendsto (fun k => ‖u k‖^2 / 2 + d k) atTop (𝓝 m)) :
    ‖b‖^2 / 2 + c ≤ m ∧ (m ≤ ‖b‖^2 / 2 + c → Tendsto u atTop (𝓝 b)) := by
  have hl : Tendsto (fun k => ‖u k - b‖^2) atTop (𝓝 (2*(m-c)-‖b‖^2)) := by
    have he := ((hc.sub hd).const_mul 2).sub (((hu b).const_mul 2).sub
      (tendsto_const_nhds (x := ‖b‖^2)))
    rw [real_inner_self_eq_norm_sq,show 2*‖b‖^2-‖b‖^2 = ‖b‖^2 by ring] at he
    apply he.congr
    intro k
    rw [norm_sub_sq_real]
    ring
  have hp := ge_of_tendsto hl (Eventually.of_forall fun _ => sq_nonneg _)
  refine ⟨by linarith only [hp],fun hm => ?_⟩
  rw [show 2*(m-c)-‖b‖^2 = 0 by linarith only [hp,hm]] at hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hl.sqrt

end Quadratic

variable {P : Problem g} {u f : ℕ → H g} {v : ℕ → U g} {R : ℝ} {a : H g} {b : U g}

theorem Drift.subseq (hp : Model P) (hd : ∀ k, Drift P (u k) (f k))
    (hb : ∀ k, ‖f k‖ ≤ R) :
    ∃ a, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 a) := by
  choose h F hh _ _ h1 _ using fun k => (hd k).parts hp
  exact dirichlet_subseq hp.geometry hh (R := R) fun k => (h1 k).trans (hb k)

theorem Steady.subseq (hp : Model P) (hs : ∀ k, Steady P (u k) (v k))
    (hb : ∀ k, ‖v k‖ ≤ R) :
    ∃ a b, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 a) ∧
      WeakLimit (v ∘ σ) b ∧ Steady P a b := by
  have hd (k : ℕ) := (steady_iff_drift hp.geometry).mp (hs k)
  have hi (k : ℕ) : ‖inject hp.geometry (v k)‖ ≤ R := by rw [LinearIsometry.norm_map]; exact hb k
  obtain ⟨a,σ,hσ,ha⟩ := Drift.subseq hp hd hi
  obtain ⟨b,τ,hτ,hw⟩ := weak_subseq (u := v ∘ σ) (R := R) (fun k => hb _)
  have ha' := ha.comp hτ.tendsto_atTop
  exact ⟨a,b,σ ∘ τ,hσ.comp hτ,ha',hw,(steady_iff_drift hp.geometry).mpr
    (Drift.strong_weak hp (fun k => hd (σ (τ k))) ha'
      (hw.map (inject hp.geometry).toContinuousLinearMap) (R := R) (fun _ => hi _))⟩

theorem Model.minimizing_steady_subseq (hp : Model P) (hs : ∀ k, Steady P (u k) (v k))
    (hl : Tendsto (fun k => running P (u k) (v k)) atTop (𝓝 (m P))) :
    ∃ a b, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 a) ∧
      Tendsto (v ∘ σ) atTop (𝓝 b) ∧ (a,b) ∈ optima P := by
  obtain ⟨C,hC⟩ := hl.bddAbove_range
  have hb (k : ℕ) : ‖v k‖ ≤ Real.sqrt (2*C) :=
    Real.le_sqrt_of_sq_le ((div_le_iff₀' two_pos).mp
      ((hp.running_effort _ _).trans (hC (mem_range_self k))))
  obtain ⟨a,b,σ,hσ,ha,hw,hab⟩ := Steady.subseq hp hs hb
  have ht : Continuous (fun z => P.β/2 * ‖observe g z - target hp‖^2) := by fun_prop
  have he := hl.comp hσ.tendsto_atTop
  simp only [hp.running_eq,Function.comp_def] at he
  have hq := hw.quadratic ((ht.tendsto _).comp ha) he
  have hm := hab.m_le hp
  rw [hp.running_eq] at hm
  refine ⟨a,b,σ,hσ,ha,hq.2 hm,(mem_optima_iff hp).mpr ⟨hab,?_⟩⟩
  rw [hp.running_eq]
  exact le_antisymm hq.1 hm

theorem Model.m_least (hp : Model P) : IsLeast (steadyCosts P) (m P) := by
  obtain ⟨w,hw,hl⟩ := mem_closure_iff_seq_limit.mp (hp.m_glb.mem_closure hp.steadyCosts_nonempty)
  choose u v hs he using hw
  have h : w = fun k => running P (u k) (v k) := funext he
  rw [h] at hl
  obtain ⟨a,b,_,_,_,_,hab⟩ := hp.minimizing_steady_subseq hs hl
  obtain ⟨hs',he'⟩ := (mem_optima_iff hp).mp hab
  exact ⟨⟨a,b,hs',he'.symm⟩,hp.m_glb.1⟩

theorem Model.optima_nonempty (hp : Model P) : (optima P).Nonempty := by
  obtain ⟨a,b,hs,he⟩ := hp.m_least.1
  exact ⟨(a,b),(mem_optima_iff hp).mpr ⟨hs,he.symm⟩⟩

theorem Model.optima_compact (hp : Model P) : IsCompact (optima P) := by
  rw [isCompact_iff_isSeqCompact]
  intro w hw
  have he (k : ℕ) := (mem_optima_iff hp).mp (hw k)
  obtain ⟨a,b,σ,hσ,ha,hb,hm⟩ := hp.minimizing_steady_subseq
    (fun k => (he k).1) (tendsto_const_nhds.congr fun k => (he k).2.symm)
  exact ⟨(a,b),hm,σ,hσ,ha.prodMk_nhds hb⟩

theorem Model.wells_nonempty (hp : Model P) : (wells P).Nonempty :=
  hp.optima_nonempty.image _

theorem Model.wells_compact (hp : Model P) : IsCompact (wells P) :=
  hp.optima_compact.image continuous_fst

end HeatSelection
