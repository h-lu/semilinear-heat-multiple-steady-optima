module

public import HeatProof.Feedback

/-!
# The uniformly bounded optimality system with free terminal state
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

variable {p q l w : Path g} {hp : Model P} {A N : ℝ}

/-- A solution of the equations, with no optimality claim. -/
structure System (hp : Model P) (T : ℝ) (x : H g) (u : Input g) (y p : Path g) (R : ℝ) : Prop where
  state : Heat P T x u y
  adj : Adjoint P T y p
  input : ∀ᵐ r ∂dt 0 T, u r = -cut (du_le_dx hp.geometry) (p r)
  stateBound : ∀ r ∈ Icc 0 T, BoundedBy (y r) R
  adjBound : ∀ r ∈ Icc 0 T, BoundedBy (p r) R

theorem System.backward (h : System hp T x u y p R) :
    ∃ q l, Backward hp T y p q l := by
  obtain ⟨_,h₀,q,l,hd,he⟩ := h.adj
  exact ⟨q,l,h₀,hd,he⟩

theorem System.represent (h : System hp T x u y p R) :
    ∃ w, Represents T u p w := by
  obtain ⟨q,l,hb⟩ := h.backward
  exact (hb.sup_continuous h.state.1 h.stateBound h.adjBound).represent hp.geometry h.adjBound h.input

theorem Model.optimal_system (hp : Model P) (hR : 0 ≤ R) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      BoundedBy x R → Optimal P T x u y → ∃ p, System hp T x u y p S := by
  obtain ⟨M,hM,hm⟩ := hp.optimal_input_bound (R*‖ones g‖)
  let D := stateCap g R (R*‖ones g‖) M
  obtain ⟨A,N,ha,_,hb⟩ := hp.backward D
  refine ⟨max D A,ha.trans (le_max_right _ _),?_⟩
  intro T x u y hx hy
  have h := hy.1.bounded hp hx.norm_le hx hR (hm hx.norm_le hy) hM
  obtain ⟨p,q,l,he,hA,_⟩ := hb hy.1.1 hy.1.2.2.1 h
  exact ⟨p,hy.1,he.adjoint hy.1.1,hy.stationary he hx hR hA ha,
    fun _ hr => (h _ hr).mono (le_max_left _ _),
    fun _ hr => (hA _ hr).mono (le_max_right _ _)⟩

end HeatSelection
