module

public import HeatProof.FastClosing

/-!
# Closedness of the two heat equations under uniform limits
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


variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {x : ℝ → B} {u : ℕ → ℝ → B}

theorem integral_subseq (hc : ∀ᶠ n in atTop, ContinuousOn (u n) S)
    (hu : TendstoUniformlyOn u x atTop S) (hi : Icc s t ⊆ S) (ht : s ≤ t) :
    Tendsto (fun n => ∫ r in s..t, u n r) atTop (𝓝 (∫ r in s..t, x r)) := by
  have hx := hu.continuousOn hc.frequently
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := ε/(1+|t-s|)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hc,Metric.tendstoUniformlyOn_iff.mp hu _ hη] with n hn hh
  rw [dist_comm,dist_eq_norm,← intervalIntegral.integral_sub
    (on_integrable hx hi ht) (on_integrable hn hi ht)]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) ?_)
  · exact (mul_lt_mul_of_pos_left (lt_one_add _) hη).trans_eq (div_mul_cancel₀ _
      (by positivity))
  intro r hr
  have hm := uIoc_subset_uIcc hr
  rw [uIcc_of_le ht] at hm
  rw [← dist_eq_norm]
  exact (hh _ (hi hm)).le

theorem Graph.limit (hg : Allowed g) {x y : ℕ → E g} {a b : E g}
    (h : ∀ᶠ n in atTop, Graph V (x n) (y n))
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) : Graph V a b := by
  rw [graph_iff hg]
  have hh := (G hg).continuous.continuousAt.tendsto.comp (hy.sub
    (V.continuous.continuousAt.tendsto.comp hx))
  exact tendsto_nhds_unique hx (hh.congr' (h.mono fun n he => ((graph_iff hg).mp he).symm))

theorem Arc.limit (hg : Allowed g) {U W : ℕ → ℝ → E g}
    (h : ∀ᶠ n in atTop, Arc V S (U n) (W n))
    (hu : TendstoUniformlyOn U X atTop S) (hw : TendstoUniformlyOn W f atTop S) :
    Arc V S X f := by
  have hx := h.mono (fun _ hh => hh.cont)
  have hf := h.mono (fun _ hh => hh.force)
  refine ⟨hu.continuousOn hx.frequently,hw.continuousOn hf.frequently,?_⟩
  intro s t hs ht
  exact Graph.limit hg (h.mono fun n he => he.eq hs ht)
    (integral_subseq hx hu hs ht)
    (((hu.tendsto_at (hs (right_mem_Icc.mpr ht))).sub
      (hu.tendsto_at (hs (left_mem_Icc.mpr ht)))).sub (integral_subseq hf hw hs ht))

end Spectral
end HeatSelection.Switch
