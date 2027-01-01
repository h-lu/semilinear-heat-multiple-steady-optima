module

public import HeatProof.PeriodicTrace

/-!
# The two scalar increments and the complementary heat equation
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


namespace Arc

theorem fast (h : Arc D.ref S X f) :
    Arc D.ref S (fun r => D.fast (X r)) (fun r => D.fast (f r)) := by
  refine ⟨D.fast.continuous.comp_continuousOn h.cont,D.fast.continuous.comp_continuousOn h.force,?_⟩
  intro s t hs ht
  rw [D.fast.intervalIntegral_comp_comm (on_integrable h.cont hs ht),
    D.fast.intervalIntegral_comp_comm (on_integrable h.force hs ht),← map_sub,← map_sub]
  exact D.fast_graph (h.eq hs ht)

theorem vel (h : Arc D.ref S X f) (hs : Icc a b ⊆ S) :
    Primitive a b (fun r => D.velCoord (X r)) (fun r => D.velCoord (f r)) := by
  refine ⟨(D.velCoord.continuous.comp_continuousOn (h.force.mono hs)).integrableOn_Icc,?_⟩
  intro t ht
  have hi := (Icc_subset_Icc_right ht.2).trans hs
  have he := (D.split_graph (h.eq hi ht.1)).2
  rw [map_sub,map_sub] at he
  rw [dt_integral ht.1,D.velCoord.intervalIntegral_comp_comm (on_integrable h.force hi ht.1)]
  linarith only [he]

theorem pos (h : Arc D.ref S X f) (hs : Icc a b ⊆ S) :
    Primitive a b (fun r => D.posCoord (X r))
      (fun r => D.velCoord (X r)+D.posCoord (f r)) := by
  have hh := D.velCoord.continuous.comp_continuousOn h.cont
  have hj := D.posCoord.continuous.comp_continuousOn h.force
  refine ⟨((hh.add hj).mono hs).integrableOn_Icc,?_⟩
  intro t ht
  have hi := (Icc_subset_Icc_right ht.2).trans hs
  have he := (D.split_graph (h.eq hi ht.1)).1
  rw [map_sub,map_sub] at he
  rw [dt_integral ht.1,intervalIntegral.integral_add
    (on_integrable (x := fun r => D.velCoord (X r)) hh hi ht.1)
    (on_integrable (x := fun r => D.posCoord (f r)) hj hi ht.1),
    D.velCoord.intervalIntegral_comp_comm (on_integrable h.cont hi ht.1),
    D.posCoord.intervalIntegral_comp_comm (on_integrable h.force hi ht.1)]
  linarith only [he]

end Arc

theorem scalar_return {y : ℝ → ℝ} (hp : Primitive 0 t y y) (ht : 0 < t)
    (he : y t = y 0) : ∀ r ∈ Icc 0 t, y r = 0 := by
  have hv : Primitive 0 t (fun r => Real.exp (-r)) (fun r => -Real.exp (-r)) :=
    Primitive.of_deriv_all (by fun_prop) (by
      intro s
      simpa using (hasDerivAt_id' s).neg.exp) ht.le
  have hh (r : ℝ) (hr : r ∈ Icc 0 t) : y r * Real.exp (-r) = y 0 := by
    have ha := (hp.prod hv ht.le).2 r hr
    simpa only [neg_zero,Real.exp_zero,mul_one,mul_neg,add_neg_cancel,integral_zero,add_zero] using ha
  have h₀ := hh t (right_mem_Icc.mpr ht.le)
  have hz : y 0 = 0 := by
    by_contra hn
    rw [he,mul_eq_left₀ hn] at h₀
    exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)).ne h₀
  intro r hr
  exact (mul_eq_zero.mp ((hh r hr).trans hz)).resolve_right (Real.exp_pos _).ne'

end Spectral
end HeatSelection.Switch
