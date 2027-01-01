module

public import HeatProof.ReplaySupport

/-!
# Upper supports along optimal and asymptotically optimal paths
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}


theorem Model.optimal_support (hp : Model P) (hR : 0 ≤ R) :
    ∃ S C : ℝ, 0 ≤ S ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      BoundedBy x R → Optimal P T x u y →
      ∃ p, System hp T x u y p S ∧ SupportsAt (value P T) R x (p 0) C := by
  obtain ⟨M,hM,hm⟩ := hp.optimal_input_bound (R*‖ones g‖)
  let S := stateCap g R (R*‖ones g‖) M
  obtain ⟨A,C,_,ha,_,hd⟩ := hp.replays hR hM
  refine ⟨max S A,C,ha.trans (le_max_right _ _),?_⟩
  intro T x u y hx hy
  have hu := hm hx.norm_le hy
  have h := hy.1.bounded hp hx.norm_le hx hR hu hM
  obtain ⟨p,he⟩ := hd hx hy.1 hu
  obtain ⟨q,l,hb⟩ := he.backward
  refine ⟨p,⟨hy.1,hb.adjoint hy.1.1,hy.stationary hb hx hR he.bounded ha,
    fun _ hr => (h _ hr).mono (le_max_left _ _),
    fun _ hr => (he.bounded _ hr).mono (le_max_right _ _)⟩,?_⟩
  intro c hc
  rw [← hy.cost_eq]
  exact he.data c hc

theorem Replay.prefix (h : Replay hp (T+t) R A C δ x (joinAt T u v) (joinAt T y z) p)
    (hy : Heat P T x u y) (hz : Optimal P t (y T) v z) (hd : 0 < δ) :
    LocalAdjoint P T y p ∧ (∀ r ∈ Icc 0 T, BoundedBy (p r) A) ∧
    δ * (∫ r, ‖controlGradient hp.geometry u p r‖^2 ∂dt 0 T) ≤
      cost P T u y + value P t (y T) - value P (T+t) x ∧
    ∀ c, BoundedBy c R →
      value P (T+t) c - value P (T+t) x ≤ ⟪p 0,c-x⟫_ℝ + C*‖c-x‖^2 +
        (cost P T u y + value P t (y T) - value P (T+t) x) := by
  obtain ⟨q,l,he⟩ := h.backward
  have hh : LocalAdjoint P (T+t) (joinAt T y z) p := ⟨q,l,he.derivatives,he.equation⟩
  have ht := le_add_of_nonneg_right (a := T) hz.1.1
  rw [← hz.cost_eq,← hy.join_cost hz.1 hp]
  refine ⟨hh.restrict ht join_left,fun r hr => h.bounded _ (Icc_subset_Icc le_rfl ht hr),?_,?_⟩
  · have hj := hy.join hz.1 hp
    exact (mul_le_mul_of_nonneg_left (grad_restrict hp.geometry hz.1.1 hj.2.1
      (hh.continuous hj.1)) hd.le).trans h.control
  intro c hc
  linarith only [h.data c hc]

end HeatSelection
