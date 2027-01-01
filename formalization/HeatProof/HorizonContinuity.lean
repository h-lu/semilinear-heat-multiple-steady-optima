module

public import HeatProof.SupportAsymptotic

/-!
# Continuity in the horizon from the optimal state bound and zero-control extension
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {hp : Model P} {T s t r L M S R C A B : ℝ} {x c d : H g}
    {u : Input g} {y p v q l : Path g}


theorem Model.value_time_cont (hp : Model P) (x : H g) :
    ContinuousOn (fun T => value P T x) (Ici 0) := by
  obtain ⟨S,_,hh⟩ := hp.optimal_bound ‖x‖
  have hC : 0 ≤ zeroRate hp S := mul_nonneg (half_pos hp.beta_pos).le (sq_nonneg _)
  have hi {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
      dist (value P t x) (value P s x) ≤ zeroRate hp S*dist t s := by
    obtain ⟨a,y,ho,he⟩ := hp.optimal_exists hs x
    obtain ⟨z,hz,_⟩ := hp.heat_exists (sub_nonneg.mpr ht) (y s) (u := fun _ => 0) MemLp.zero
    have hl := ho.1.join_value hp (sub_nonneg.mpr ht)
    have hk := (hz.value_le hp).trans (hz.zero_rate hp (hh le_rfl ho s (right_mem_Icc.mpr hs)))
    rw [he,add_sub_cancel] at hl
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hp.value_mono hs ht x)),
      Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith only [hl,hk]
  apply LipschitzOnWith.continuousOn (K := ⟨zeroRate hp S,hC⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rcases le_total t s with h|h
  · exact hi ht h
  rw [dist_comm,dist_comm s]
  exact hi hs h

end HeatSelection
