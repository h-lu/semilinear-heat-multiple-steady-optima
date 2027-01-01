module

public import HeatProof.PeriodicLift

/-!
# Fredholm solution of the coupled periodic Dirichlet equations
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


namespace Window

theorem compact (hg : Allowed g) (ht : 0 < t) : IsCompactOperator (solver hg ht) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall (solver hg ht).toLinearMap
    zero_lt_one).mpr
  apply compact_closure_of_subseq
  intro U hU
  choose F hF he using hU
  have hz (n) : ClosedArc 0 t (lift ht (U n)) (lift ht (F n)) := by
    rw [← he n]
    exact solve_closed hg ht _
  obtain ⟨Z,hz',σ,hσ,hu⟩ := diagonal_compact hg ht zero_le_one hz
    (fun n r _ => (lift_bound ht _ r).trans (mem_closedBall_zero_iff.mp (hF n)))
  refine ⟨wrap Z hz',σ,hσ,ContinuousMap.tendsto_iff_tendstoUniformly.mpr ?_⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe] at hu
  have ht' (n : ℕ) (r : Icc 0 t) : lift ht (U (σ n)) r.val = (U (σ n)) r :=
    at_time _ ht r.property
  simp only [Function.comp_apply,ht'] at hu
  exact hu

def multiply (t : ℝ) (V : Mat g) : Window g t →L[ℝ] Window g t :=
  LinearMap.mkContinuous (f := {
    toFun := fun u => ⟨fun r => V (u r),V.continuous.comp u.continuous⟩
    map_add' := fun u v => by ext1 r; exact map_add V _ _
    map_smul' := fun c u => by ext1 r; exact map_smul V _ _ })
    ‖V‖ fun u => by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun r => ?_
      exact (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm r) (norm_nonneg _))

theorem solve_graph (hg : Allowed g) (ht : 0 < t) {u v : Window g t}
    (he : u = solver hg ht (v-(-multiply t V) u)) : ClosedArc V t (lift ht u) (lift ht v) := by
  have hh := solve_closed hg ht (v-(-multiply t V) u)
  rw [← he] at hh
  refine ⟨arc_total.mpr ⟨hh.1.congr (fun _ _ => rfl) ?_,(lift_cont _ _).continuousOn⟩,hh.2⟩
  intro r hr
  rw [total,neg_apply,sub_neg_eq_add,at_time _ ht hr,at_time _ ht hr,at_time _ ht hr]
  exact add_comm _ _

theorem fredholm (hg : Allowed g) (ht : 0 < t)
    (hk : ∀ x, ClosedArc V t x 0 → EqOn x 0 (Icc 0 t))
    (hf : ContinuousOn f (Icc 0 t)) : ∃ X, ClosedArc V t X f := by
  have hu : IsUnit (1+solver hg ht*(-multiply t V)) := by
    apply invert (compact hg ht)
    intro x hx
    have hm := hk (lift ht x) (solve_graph hg ht hx)
    exact lift_inj ht hm
  let y := wrap f hf
  let x := solve (solver hg ht) (-multiply t V) y
  have hh := solve_graph (V := V) hg ht ((solve_iff hu x y).mpr rfl)
  exact ⟨_,hh.1.congr (fun _ _ => rfl) (lift_wrap ht hf).symm,hh.2⟩

end Window

end Spectral
end HeatSelection.Switch
