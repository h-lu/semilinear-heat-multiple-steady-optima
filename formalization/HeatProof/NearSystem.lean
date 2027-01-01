module

public import HeatProof.LoopPrefix

/-!
# A periodic perturbation followed by a free-end global minimizer
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R D E M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}

variable {N μ ε η : ℝ} {w h : Path g}

structure NearSystem (hp : Model P) (L T : ℝ) (u : Input g) (y p : Path g)
    (S C : ℝ) : Prop where
  state : Balance P 0 T y (force hp.geometry u)
  adj : Adjoint P T y p
  stateBound : ∀ r ∈ Icc 0 T, BoundedBy (y r) S
  adjBound : ∀ r ∈ Icc 0 T, BoundedBy (p r) S
  inputBound : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ S
  input : MemLp u 2 (dt 0 T)
  exact_tail : ∀ᵐ r ∂dt L T, controlGradient hp.geometry u p r = 0
  estimate : (∫ r, ‖controlGradient hp.geometry u p r‖^2 ∂dt 0 T) ≤ C

theorem Model.near_system (hp : Model P) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    ∃ S d : ℝ, 0 ≤ S ∧ 0 < d ∧ ∀ ⦃L θ C : ℝ⦄ ⦃u : Input g⦄ ⦃y : Path g⦄,
      Loop P L u y → BoundedBy (y 0) R → (∀ᵐ r ∂dt 0 L, ‖u r‖ ≤ M) →
      0 < θ → excess P L u y ≤ C →
      ∀ᶠ T : ℝ in atTop, ∃ v z p, Optimal P T (y 0) v z ∧
        NearSystem hp L (L+T) (joinAt L u v) (joinAt L y z) p S ((C+θ)/d) := by
  obtain ⟨W,hl⟩ := hp.has_correction
  obtain ⟨N,hN,hn⟩ := hp.optimal_input_bound (R*‖ones g‖)
  let B := max M N
  have hB : 0 ≤ B := hM.trans (le_max_left _ _)
  let D := stateCap g R (R*‖ones g‖) B
  obtain ⟨A,_,hA,_,hb⟩ := hp.backward D
  obtain ⟨d,hd,hg⟩ := hp.gradient_bound (S := D) hR hB hA
  let S := max B (max D A)
  have hbs : B ≤ S := le_max_left _ _
  have hds : D ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have has : A ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨S,d,hB.trans hbs,hd,?_⟩
  intro L θ C u y hy hx hu hθ hc
  filter_upwards [eventually_gt_atTop 0,(hy.value_gap hl).eventually_lt_const
    (hc.trans_lt (lt_add_of_pos_right _ hθ))] with T ht he
  obtain ⟨v,z,hz,_⟩ := hp.optimal_exists ht.le (y 0)
  have hz' : Optimal P T (y L) v z := by rwa [hy.2.2]
  have hx' : BoundedBy (y L) R := by rwa [hy.2.2]
  have hj := hy.2.1.join hz'.1 hp
  have hi := join_input_le hy.1.le ht.le
    (hu.mono fun _ h => h.trans (le_max_left M N))
    ((hn hx.norm_le hz).mono fun _ h => h.trans (le_max_right M N))
  have hs := hj.bounded hp hx.norm_le hx hR hi hB
  obtain ⟨p,q,l,hp',ha,_⟩ := hb (add_nonneg hy.1.le ht.le) hj.2.2.1 hs
  refine ⟨v,z,p,hz,hy.balance_initial hp hj (add_pos hy.1 ht),hp'.adjoint hj.1,
    fun r hr => (hs r hr).mono hds,fun r hr => (ha r hr).mono has,
    hi.mono (fun _ h => h.trans hbs),hj.2.1,hp'.join_feedback hy.1.le hz' hx' hR ha hA u,?_⟩
  apply (le_div_iff₀' hd).mpr
  refine (hg hx hj hi hs hp' ha).trans ?_
  rw [hy.2.1.join_cost hz'.1 hp,hz'.cost_eq]
  exact he.le

end HeatSelection
