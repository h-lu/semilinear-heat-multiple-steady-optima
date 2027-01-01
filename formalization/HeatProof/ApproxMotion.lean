module

public import HeatProof.SourceClosure

/-!
# Integral errors of the linearized state and adjoint
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ α : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L ε δ : ℝ}


def linFPath (hg : Allowed g) (D : Linearized P a b) (x p : Path g) : Path g :=
  fun r => linForward hg D (x r) (p r)

def linBPath (D : Linearized P a b) (x p : Path g) : Path g :=
  fun r => linBackward D (x r) (p r)

theorem linF_cont (hg : Allowed g) (D : Linearized P a b)
    (hx : ContinuousOn x (Icc 0 T)) (hb : ContinuousOn p (Icc 0 T)) :
    ContinuousOn (linFPath hg D x p) (Icc 0 T) :=
  (D.Q.continuous.comp_continuousOn hx).neg.sub
    ((feedbackMap hg).continuous.comp_continuousOn hb)

theorem linB_cont (D : Linearized P a b) (hx : ContinuousOn x (Icc 0 T))
    (hb : ContinuousOn p (Icc 0 T)) : ContinuousOn (linBPath D x p) (Icc 0 T) :=
  (D.Q.continuous.comp_continuousOn hb).neg.add (D.M.continuous.comp_continuousOn hx)

structure ApproxMotion (hg : Allowed g) (D : Linearized P a b) (T δ : ℝ)
    (x p v q h l : Path g) : Prop where
  state : Derivatives 0 T x v h
  costate : Derivatives 0 T p q l
  error : (∫ r, pairSq (forwardR hg D 0 (x r) (p r) (v r) (h r))
    (backwardR D 0 (x r) (p r) (q r) (l r)) ∂dt 0 T) ≤ δ

theorem ApproxMotion.restrict (hm : ApproxMotion hg D T δ x p v q h l)
    (ht : 0 ≤ t) (ht' : t ≤ T) : ApproxMotion hg D t δ x p v q h l := by
  obtain ⟨hf,hb⟩ := residual_mem hg D 0 hm.state hm.costate (ht.trans ht')
  exact ⟨hm.state.restrict le_rfl ht',hm.costate.restrict le_rfl ht',
    (integral_mono_measure (dt_mono le_rfl ht') (Eventually.of_forall fun _ =>
      pairSq_nonneg _ _) ((norm_sq_integrable hf).add (norm_sq_integrable hb))).trans hm.error⟩

theorem ApproxMotion.errors (hm : ApproxMotion hg D T δ x p v q h l) (ht : 0 ≤ T) :
    (∫ r, ‖(v-h) r - linFPath hg D x p r‖^2 ∂dt 0 T) ≤ δ ∧
    (∫ r, ‖(-q-l) r - linBPath D x p r‖^2 ∂dt 0 T) ≤ δ := by
  obtain ⟨hf,hb⟩ := residual_mem hg D 0 hm.state hm.costate ht
  have he := hm.error
  unfold pairSq at he
  rw [integral_add (norm_sq_integrable hf) (norm_sq_integrable hb)] at he
  have hF := (le_add_of_nonneg_right (integral_nonneg (μ := dt 0 T)
    (fun r => sq_nonneg ‖backwardR D 0 (x r) (p r) (q r) (l r)‖))).trans he
  have hB := (le_add_of_nonneg_left (integral_nonneg (μ := dt 0 T)
    (fun r => sq_nonneg ‖forwardR hg D 0 (x r) (p r) (v r) (h r)‖))).trans he
  simp only [fun X Y V H => (residual_eq hg D X Y V 0 H 0).1] at hF
  simp only [fun X Y Q L => (residual_eq hg D X Y 0 Q 0 L).2] at hB
  exact ⟨hF,hB⟩

theorem expPair_le {X Y : H g} (ha : 0 ≤ α) (ht : 0 ≤ t)
    (he : expPair α t X Y ≤ 1) : pairSq X Y ≤ 1 := by
  have h := Real.one_le_exp (mul_nonneg ha ht)
  exact (le_mul_of_one_le_left (pairSq_nonneg X Y) (one_le_pow₀ h)).trans he

theorem expPair_bounds {X Y : H g} (ha : 0 ≤ α) (ht : 0 ≤ t)
    (he : expPair α t X Y ≤ 1) : ‖X‖ ≤ 1 ∧ ‖Y‖ ≤ 1 := by
  have hb := expPair_le ha ht he
  unfold pairSq at hb
  constructor <;> nlinarith [sq_nonneg ‖X‖,sq_nonneg ‖Y‖]

end HeatSelection
