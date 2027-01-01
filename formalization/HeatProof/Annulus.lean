module

public import HeatProof.ReactionShape

/-!
# The smooth target and reference adjoint on the annulus
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


theorem lap_eq (hs : ContDiff ℝ ∞ N) : Laplacian.laplacian N = lap N := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis N
    (EuclideanSpace.basisFun (Fin g.n) ℝ)]
  funext x
  rw [lap,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [partial_partial hs,iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
    rfl

theorem model (hg : Allowed g) (hN : Test (annulus g) N) (he : |ε| ≤ 1) (hb : 0 < β)
    (Λ : ℝ) : Model (family g N ε β Λ) := by
  refine ⟨hg,hb,(reaction_diff N ε β Λ).of_le (by simp),reaction_mono N β Λ he,?_,?_⟩
  · change (0:ℝ) + ε * shape 0 = 0
    simp
  refine (continuous_mem_dx ?_ _).mono_measure (dz_le_dx g)
  change Continuous fun x => -(Λ / (β * ε)) * (-Laplacian.laplacian N x + N x)
  rw [lap_eq hN.1]
  exact continuous_const.mul ((lap_smooth hN.1).continuous.neg.add hN.1.continuous)

variable (hN : Test (annulus g) N)

def bump (hN : Test (annulus g) N) := field N hN.1.continuous
def lapBump (hN : Test (annulus g) N) := field (lap N) (lap_smooth hN.1).continuous

theorem bump_eq : ⇑(bump hN) =ᵐ[dx g] N := field_ae
theorem lapBump_eq : ⇑(lapBump hN) =ᵐ[dx g] Laplacian.laplacian N := by
  rw [lap_eq hN.1]
  exact field_ae

theorem bump_graph : Dirichlet (bump hN) (lapBump hN) := by
  have ht : Test (domain g) N := ⟨hN.1,hN.2.1,fun _ h => (hN.2.2 h).1⟩
  refine ⟨(firstPair N ht.1).2,hessian ht.1,trace_iff.mpr
    ((testPairs g).le_topologicalClosure ⟨N,ht,rfl⟩),
    fun i j => weakD_smooth (smooth_partial ht.1 i) j,lap_field ht.1⟩

include hN

theorem off_exterior {x : Space g} (hx : x ∉ exterior g) :
    N x = 0 ∧ Laplacian.laplacian N x = 0 := by
  have ha : x ∉ annulus g := fun h => hx ⟨h.1,fun e => h.2 (Metric.ball_subset_closedBall e)⟩
  refine ⟨hN.vanish ha,?_⟩
  rw [lap_eq hN.1,lap,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => ((hN.partial_isTest i).partial_isTest i).vanish ha

theorem off_control {x : Space g} (hx : x ∈ actuator g) : N x = 0 :=
  hN.vanish (fun h => h.2 (Metric.ball_subset_closedBall hx))

theorem bump_input (hg : Allowed g) : cut (du_le_dx hg) (bump hN) = 0 := by
  apply Lp.ext
  filter_upwards [cut_ae (du_le_dx hg) (bump hN),
    ae_mono (du_le_dx hg) (bump_eq hN),ae_restrict_mem (actuator_measurable g),
    Lp.coeFn_zero ℝ 2 (du g)] with x hc he hx h0
  rw [hc,he,off_control hN hx,h0]
  rfl

end HeatSelection.Switch
