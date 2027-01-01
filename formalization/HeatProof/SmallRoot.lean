module

public import HeatProof.EvenPencil

/-!
# The positive real root in a uniform regularization interval
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral

namespace Datum
variable (D : Datum g) {X Y Z F : E g} {V : Mat g} {r s t : ℝ}


theorem nearby :
    ∀ᶠ p : Mat g × ℝ in 𝓝 (D.ref,0), D.OK p.1 p.2 ∧ D.OK p.1 (-p.2) ∧
      D.inertia/2 ≤ D.curvature p.1 0 p.2 ∧ 0 < D.curvature p.1 (-p.2) p.2 := by
  have hv : Tendsto Prod.fst (𝓝 (D.ref,(0:ℝ))) (𝓝 D.ref) := continuous_fst.tendsto _
  have ht : Tendsto Prod.snd (𝓝 (D.ref,(0:ℝ))) (𝓝 (0:ℝ)) := continuous_snd.tendsto _
  have hn := ht.neg
  rw [neg_zero] at hn
  have hu : ∀ᶠ p : Mat g × ℝ in 𝓝 (D.ref,0), D.OK p.1 p.2 :=
    D.open_ok.mem_nhds (x := (D.ref,0)) D.ok_ref
  exact hu.and (((hv.prodMk_nhds hn).eventually hu).and
    (((curvature_limit hv tendsto_const_nhds ht).eventually_const_le (half_lt_self D.inertia_pos)).and
      ((curvature_limit hv hn ht).eventually_const_lt D.inertia_pos)))

structure Root (V : Mat g) (s : ℝ) : Prop where
  pos : 0 < s
  sym : Symplectic V
  zero : D.OK V 0
  plus : D.OK V s
  minus : D.OK V (-s)
  vanish : D.scalar V s = 0
  lower : D.inertia/2 ≤ D.curvature V 0 s
  pair : 0 < D.curvature V (-s) s

theorem scalar_cont : ContinuousAt (fun V => D.scalar V 0) D.ref := by
  have hc := (D.cont_scalar D.ok_ref).tendsto.comp
    ((show Tendsto id (𝓝 D.ref) (𝓝 D.ref) from tendsto_id).prodMk_nhds (tendsto_const_nhds (x := (0:ℝ))))
  simpa only [ContinuousAt,Function.comp_def,id_eq] using hc

theorem root_exists :
    ∀ᶠ V in 𝓝 D.ref, Symplectic V → 0 < D.scalar V 0 → ∃ s, D.Root V s := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp D.nearby
  let d := δ/2
  have hd : 0 < d := half_pos hδ
  have hlim := D.scalar_cont.tendsto
  simp only [D.scalar_ref] at hlim
  filter_upwards [Metric.ball_mem_nhds D.ref hδ,hlim.eventually_lt_const
    (mul_pos (sq_pos_of_pos hd) (half_pos D.inertia_pos))] with V hv hq
  intro hV h₀
  have ht (t : ℝ) (h : t ∈ Icc 0 d) := he (y := (V,t)) (by
    rw [Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hv)
      (by rw [Real.dist_eq,sub_zero,abs_of_nonneg h.1];exact h.2.trans_lt (half_lt_self hδ)))
  have hf : ContinuousOn (D.scalar V) (Icc 0 d) := by
    intro t h
    refine ContinuousAt.continuousWithinAt ?_
    have hc := (D.cont_scalar (ht t h).1).tendsto.comp
      ((tendsto_const_nhds (x := V)).prodMk_nhds (show Tendsto id (𝓝 t) (𝓝 t) from tendsto_id))
    simpa only [ContinuousAt,Function.comp_def,id_eq] using hc
  have ha := (ht 0 (left_mem_Icc.mpr hd.le)).1
  have hb := ht d (right_mem_Icc.mpr hd.le)
  have hl : D.scalar V d ≤ 0 := by
    rw [ha.evaluate hb.1 hV]
    exact sub_nonpos.mpr (hq.le.trans (mul_le_mul_of_nonneg_left hb.2.2.1 (sq_nonneg d)))
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hd.le hf (show (0:ℝ) ∈ _ from ⟨hl,h₀.le⟩)
  have hi := ht s hs
  exact ⟨s,hs.1.lt_of_ne (by rintro rfl;exact h₀.ne' hs'),hV,ha,hi.1,hi.2.1,hs',
    hi.2.2.1,hi.2.2.2⟩

end Datum
end HeatSelection.Switch
