module

public import HeatProof.WeightShift

/-!
# Weighted maxima for almost homogeneous equations stay near an endpoint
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

theorem line_middle (hb : LineEstimate hg D σ C) (hC : 0 < C)
    (hμ : 0 < μ) (h₀ : 12*C*μ^2 ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ⦃s t T : ℝ⦄ ⦃x p v q h l : Path g⦄,
      Derivatives s T x v h → Derivatives s T p q l →
      smallResidual hg D σ μ s T x p v q h l →
      (∀ r ∈ Icc s T, pairSq (x r) (p r) ≤ 1) →
      B ≤ t-s → B ≤ T-t → pairSq (x t) (p t) < 1 := by
  let k := Real.sqrt (2*(μ^2+σ^2))
  let L := 2*k^2 + 4*(‖D.Q‖^2+‖D.M‖^2+1)
  let A := Real.sqrt ((4+2*L)*(40*1/μ))*Real.exp μ
  have hL : 0 ≤ L := by unfold L;positivity
  have hA : 0 < A := by unfold A;positivity
  obtain ⟨B,_,hB⟩ := small_layers hA hμ one_pos
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro s t T x p v q h l hx hp hr he hs ht
  have hs' : s ≤ t-1 := by linarith only [hs,le_max_left (1:ℝ) B]
  have ht' : t+1 ≤ T := by linarith only [ht,le_max_left (1:ℝ) B]
  have hst : s ≤ T := by linarith
  have hi := hb.inv_shell hC hμ h₀ hx hp hst hr he zero_le_one
  have hm := local_mass (pairSq_cont (hx.primitive.continuous hst) (hp.primitive.continuous hst))
    (fun _ => pairSq_nonneg _ _) hμ hi hs' ht'
  have hh := (hr.unshift.forces.point hg hx hp hL hs' ht').trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  have ha : layers A μ s T t < 1 := by
    have h₁ := hB (t := t-s) (T := T-s)
      (le_min ((le_max_right _ _).trans hs) (by
        rw [sub_sub_sub_cancel_right];exact (le_max_right _ _).trans ht))
    simpa only [layers,sub_zero,sub_sub_sub_cancel_right] using h₁
  have hj := pow_lt_one₀ (layers_nonneg hA.le μ s T t) ha (by decide : (2:ℕ) ≠ 0)
  refine hh.trans_lt (lt_of_eq_of_lt ?_ hj)
  simp only [layers,A,shell,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (4+2*L)*(40*1/μ))]
  ring

theorem RegularLine.peaks (h : RegularLine hg D (-α)) :
    ∃ μ B : ℝ, 0 < μ ∧ 1 ≤ B ∧ ∀ ⦃s t T : ℝ⦄ ⦃x p v q h l : Path g⦄,
      Derivatives s T x v h → Derivatives s T p q l →
      smallResidual hg D 0 μ s T x p v q h l →
      (∀ r ∈ Icc s T, expPair α r (x r) (p r) ≤ 1) →
      expPair α t (x t) (p t) = 1 → t-s < B ∨ T-t < B := by
  obtain ⟨C,hC,hb⟩ := h.estimate
  let μ := Real.sqrt (1/(12*C))
  have hμ : 0 < μ := by unfold μ;positivity
  have h₀ : 12*C*μ^2 ≤ 1 := by
    rw [show μ^2 = 1/(12*C) from Real.sq_sqrt (by positivity)]
    exact (le_div_iff₀' (by positivity : 0 < 12*C)).mp le_rfl
  obtain ⟨B,hB,hh⟩ := line_middle hb hC hμ h₀
  refine ⟨μ,B,hμ,hB,?_⟩
  intro s t T x p v q h l hx hp hr he h₁
  by_contra! hn
  obtain ⟨X,P₀,V,Q,H₀,L₀,hX,hP,hR,hE⟩ := hr.shift hx hp (by linarith [hn.1,hn.2]) α
  exact (hh hX hP hR (fun r h' => (hE r).trans_le (he r h')) hn.1 hn.2).ne
    ((hE t).trans h₁)

end HeatSelection
