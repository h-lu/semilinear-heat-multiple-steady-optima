module

public import HeatProof.GraphArc

/-!
# Passing from interior increments to both endpoint traces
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


open Interpolation

theorem inner_cuts (h : s < t) :
    ∃ u v : ℕ → ℝ, (∀ n, s < u n ∧ u n < v n ∧ v n < t) ∧
      Tendsto u atTop (𝓝 s) ∧ Tendsto v atTop (𝓝 t) := by
  let d := fun n => ((t-s)/3)*mesh n
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [mul_zero,d] using mesh_tendsto.const_mul ((t-s)/3)
  refine ⟨fun n => s+d n,fun n => t-d n,?_,?_,?_⟩
  · intro n
    have hp : 0 < d n := mul_pos (div_pos (sub_pos.mpr h) (by norm_num)) (mesh_pos n)
    have hl : d n ≤ (t-s)/3 := mul_le_of_le_one_right
      (div_pos (sub_pos.mpr h) (by norm_num)).le (mesh_le _)
    exact ⟨by linarith only [hp],by linarith only [h,hl],by linarith only [hp]⟩
  · simpa only [add_zero] using hd.const_add s
  simpa only [sub_zero] using hd.const_sub t

variable {B : Type} [NormedAddCommGroup B]
    {z : ℝ → B} {u v : ℕ → ℝ}

theorem end_left (hz : ContinuousOn z (Icc s t)) (h : s ≤ t)
    (he : ∀ n, u n ∈ Icc s t) (ht : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => z (u n)) atTop (𝓝 (z s)) :=
  (hz s (left_mem_Icc.mpr h)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall he⟩)

theorem end_right (hz : ContinuousOn z (Icc s t)) (h : s ≤ t)
    (he : ∀ n, u n ∈ Icc s t) (ht : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => z (u n)) atTop (𝓝 (z t)) :=
  (hz t (right_mem_Icc.mpr h)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall he⟩)

variable [NormedSpace ℝ B]

theorem int_between (hz : Integrable z (dt s t)) (h : s ≤ t)
    (he : ∀ n, s ≤ u n ∧ u n ≤ v n ∧ v n ≤ t)
    (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun n => ∫ r in u n..v n, z r) atTop (𝓝 (∫ r in s..t, z r)) := by
  have hp : Primitive s t (fun a => ∫ r, z r ∂dt s a) z :=
    ⟨hz,fun r _ => by simp [dt_same]⟩
  have hl (n : ℕ) : u n ∈ Icc s t :=
    ⟨(he n).1,(he n).2.1.trans (he n).2.2⟩
  have hr (n : ℕ) : v n ∈ Icc s t :=
    ⟨(he n).1.trans (he n).2.1,(he n).2.2⟩
  rw [← hp.sub_eq_integral (right_mem_Icc.mpr h) (left_mem_Icc.mpr h)]
  exact ((end_right (hp.continuous h) h hr hv).sub (end_left (hp.continuous h) h hl hu)).congr'
    (Eventually.of_forall fun n => hp.sub_eq_integral (hr n) (hl n))

end Spectral
end HeatSelection.Switch
