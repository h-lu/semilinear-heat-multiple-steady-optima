module

public import HeatProof.LiftTime

/-!
# Realization as a loop for the original internally controlled heat equation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {T D A E N : ℝ} {n m i k : ℕ} {U V : ℕ → ℝ → ℝ}
variable {κ : Kernels} {β : ℝ} {X Y : H (segment r R)}
    {Y₀ V₀ L₀ D₀ F₀ : ℝ → ℝ → ℝ}

theorem support_force (hg : Allowed (segment r R)) (hx : read X =ᵐ[dt (-R) R] f)
    (h : ∀ t ∈ Icc (-R) R, r ≤ |t| → f t = 0) :
    X = inject hg (cut (du_le_dx hg) X) := by
  have hc := extend_eq (actuator_measurable (segment r R)) (actuator_restrict hg)
    (cut_ae (du_le_dx hg) X)
  apply Lp.ext
  refine EventuallyEq.trans ?_ ((inject_ae hg _).trans hc).symm
  rw [Filter.EventuallyEq,axis_ae]
  filter_upwards [dt_ae_closed (-R) R,hx] with t ht hh
  by_cases hi : |t| < r
  · rw [indicator_of_mem ((axis_actuator t).mpr hi)]
  rw [indicator_of_notMem (mt (axis_actuator t).mp hi)]
  exact hh.trans (h t ht (le_of_not_gt hi))

structure Motion (R r T : ℝ) (Y V H : ℝ → ℝ → ℝ) : Prop where
  geom : Allowed (segment r R)
  period : 0 < T
  state : Joint R Y
  velocity : Joint R V
  laplace : Joint R H
  time : ∀ t, ∀ x ∈ Icc (-R) R, HasDerivAt (fun τ => Y τ x) (V t x) t
  space : ∀ t, ∃ v, Ends R (Y t) v (H t)
  returns : ∀ x ∈ Icc (-R) R, Y T x = Y 0 x
  outside : ∀ t, ∀ x ∈ Icc (-R) R, r ≤ |x| → V t x-H t x+Y t x^3 = 0

theorem Motion.loop (m : Motion R r T Y₀ V₀ L₀) :
    ∃ (u : Input (segment r R)) (y : Path (segment r R)), Continuous u ∧ Continuous y ∧
      (∀ t, read (y t) =ᵐ[dt (-R) R] Y₀ t) ∧
      ∀ (P : Problem (segment r R)), P.f = (fun t => t^3) → Loop P T u y := by
  have hr := m.geom
  have hR : 0 < R := hr.outer_pos
  let y := m.state.lift hR r
  let v := m.velocity.lift hR r
  let l := m.laplace.lift hR r
  let F := (m.state.pow 3).lift hR r
  let W t := v t-l t+F t
  let u (t : ℝ) := cut (du_le_dx hr) (W t)
  have cy := m.state.lift_cont hR r
  have cv := m.velocity.lift_cont hR r
  have cl := m.laplace.lift_cont hR r
  have cf := (m.state.pow 3).lift_cont hR r
  have cu : Continuous u := (cut (du_le_dx hr)).continuous.comp ((cv.sub cl).add cf)
  have hy (t) : read (y t) =ᵐ[dt (-R) R] Y₀ t := m.state.lift_ae hR r t
  have hv t : read (v t) =ᵐ[dt (-R) R] V₀ t := m.velocity.lift_ae hR r t
  have hl t : read (l t) =ᵐ[dt (-R) R] L₀ t := m.laplace.lift_ae hR r t
  have hf t : read (F t) =ᵐ[dt (-R) R] fun x => Y₀ t x^3 := (m.state.pow 3).lift_ae hR r t
  have hd : Derivatives 0 T y v l := by
    refine ⟨dt_memLp cv.continuousOn _,dt_memLp cl.continuousOn _,
      (m.state.primitive m.velocity hR r m.time m.period.le).2,Eventually.of_forall fun t => ?_⟩
    obtain ⟨b,hb⟩ := m.space t
    exact hb.dirichlet hr (hy t) (hl t)
  refine ⟨u,y,cu,cy,hy,fun P hP => ⟨m.period,?_,?_⟩⟩
  · have he : Balance P 0 T y (force hr u) := by
      refine ⟨v,l,F,hd,dt_memLp cf.continuousOn _,Eventually.of_forall fun t => ⟨?_,?_⟩⟩
      · rw [Reaction,axis_ae,hP]
        filter_upwards [hy t,hf t] with x ha hb
        exact hb.trans (congrArg (· ^ 3) ha.symm)
      apply support_force (f := fun x => V₀ t x-L₀ t x+Y₀ t x^3) hr _ (m.outside t)
      filter_upwards [read_add (v t-l t) (F t),read_sub (v t) (l t),hv t,hl t,hf t]
        with x a b c d e
      rw [a,b,c,d,e]
    exact (heat_iff_balance hr).mpr ⟨m.period.le,dt_memLp cu.continuousOn _,cy.continuousOn,
      rfl,fun s hs _ => he.restrict hs.le le_rfl⟩
  apply read_eq
  exact (hy T).trans (EventuallyEq.trans ((dt_ae_closed _ _).mono m.returns) (hy 0).symm)

end HeatSelection.Cubic
