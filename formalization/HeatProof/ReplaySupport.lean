module

public import HeatProof.ReplayGradient

/-!
# Simultaneous first variations with respect to data and controls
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


def SupportsAt (W : H g → ℝ) (R : ℝ) (x a : H g) (C : ℝ) : Prop :=
  ∀ c, BoundedBy c R → W c - W x ≤ ⟪a,c-x⟫_ℝ + C*‖c-x‖^2

structure Replay (hp : Model P) (T R A C δ : ℝ) (x : H g)
    (u : Input g) (y p : Path g) : Prop where
  backward : ∃ q l, Backward hp T y p q l
  bounded : ∀ r ∈ Icc 0 T, BoundedBy (p r) A
  control : δ * (∫ r, ‖controlGradient hp.geometry u p r‖^2 ∂dt 0 T) ≤
    cost P T u y - value P T x
  data : ∀ c, BoundedBy c R →
    value P T c - cost P T u y ≤ ⟪p 0,c-x⟫_ℝ + C*‖c-x‖^2

theorem Model.replays (hp : Model P) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    ∃ A C δ : ℝ, 0 ≤ A ∧ 0 < δ ∧
    ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      BoundedBy x R → Heat P T x u y → (∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) →
      ∃ p, Replay hp T R A C δ x u y p := by
  let S := stateCap g R (R*‖ones g‖) M
  obtain ⟨A,_,ha,_,hb⟩ := hp.backward S
  obtain ⟨L,hl,hL⟩ := hp.taylor_bound S
  obtain ⟨δ,hδ,hd⟩ := hp.gradient_bound (S := S) hR hM ha
  refine ⟨A,(P.β/2+A*L)/gap g,δ,ha,hδ,?_⟩
  intro T x u y hx hy hu
  have hs := hy.bounded hp hx.norm_le hx hR hu hM
  obtain ⟨p,q,l,he,hA,_⟩ := hb hy.1 hy.2.2.1 hs
  refine ⟨p,⟨q,l,he⟩,hA,hd hx hy hu hs he hA,fun c hc => ?_⟩
  obtain ⟨z,hz,_⟩ := hp.heat_exists hy.1 c hy.2.1
  exact he.replay hy hz hL ha hl hA hs (hz.bounded hp hc.norm_le hc hR hu hM)

end HeatSelection
