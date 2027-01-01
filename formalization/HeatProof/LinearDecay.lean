module

public import HeatProof.SegmentBounds

/-!
# From a strict frequency bound to exponential decay for a small relative residual
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L : ℝ}

theorem shell_edge (hμ : 0 < μ) (he : t-s ≤ K ∨ T-t ≤ K) :
    1 ≤ Real.exp (μ*K) * shell μ s T t := by
  rw [shell,mul_add,← Real.exp_add,← Real.exp_add]
  rcases he with h|h
  · exact (Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left h hμ.le])).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  exact (Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left h hμ.le])).trans
    (le_add_of_nonneg_left (Real.exp_pos _).le)

theorem PairForces.local_sup (hf : PairForces s T x p v q h l L) (hg : Allowed g)
    (hx : Derivatives s T x v h) (hp : Derivatives s T p q l)
    (hL : 0 ≤ L) (hμ : 0 < μ) (hK : 0 ≤ K)
    (hs : s+2 ≤ t) (ht : t+2 ≤ T)
    (hi : (∫ r, (shell μ s T r)⁻¹^2 * pairSq (x r) (p r) ∂dt s T) ≤ K) :
    let R := Real.sqrt ((4+2*L)*K) * Real.exp μ * Real.exp μ
    BoundedBy (x t) (layers (smoothSize g R (Real.sqrt L * R)) μ s T t) ∧
    BoundedBy (p t) (layers (smoothSize g R (Real.sqrt L * R)) μ s T t) := by
  intro R
  have hst : s ≤ T := by linarith
  have he := pairSq_cont (hx.primitive.continuous hst) (hp.primitive.continuous hst)
  have h₁ := shell_pos μ s T t
  have h₂ : 0 ≤ R * shell μ s T t := by unfold R;positivity
  have hh := hf.window hg hx hp hL (by linarith : s ≤ t-1) (by linarith) h₂ (by
    intro r hr
    have hrs : s ≤ r-1 := by linarith [hr.1]
    have hrt : r+1 ≤ T := by linarith [hr.2]
    have hm := local_mass he (fun r => pairSq_nonneg _ _) hμ hi hrs hrt
    have hb : shell μ s T r ≤ Real.exp μ * shell μ s T t := by
      simpa using shell_move hμ.le
        (abs_le.mpr (show -1 ≤ r-t ∧ r-t ≤ 1 from ⟨by linarith [hr.1],by linarith [hr.2]⟩)) s T
    refine (hf.point hg hx hp hL hrs hrt).trans ((mul_le_mul_of_nonneg_left hm
      (by positivity)).trans ?_)
    have h₃ := shell_pos μ s T r
    unfold R
    simp only [mul_pow,Real.sq_sqrt (show 0 ≤ (4+2*L)*K by positivity)]
    have hw := pow_le_pow_left₀ h₃.le hb 2
    rw [mul_pow] at hw
    linarith only [mul_le_mul_of_nonneg_left hw
      (show 0 ≤ (4+2*L)*Real.exp μ^2*K by positivity)])
  rw [show smoothSize g (R * shell μ s T t) (Real.sqrt L * (R * shell μ s T t)) =
    layers (smoothSize g R (Real.sqrt L * R)) μ s T t by unfold layers smoothSize shell;ring] at hh
  exact hh

theorem LineEstimate.decay (hb : LineEstimate hg D 0 C) (hC : 0 < C)
    (hμ : 0 < μ) (h₀ : 12*C*μ^2 ≤ 1) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃s T : ℝ⦄ ⦃x p v q h l : Path g⦄,
      Derivatives s T x v h → Derivatives s T p q l →
      smallResidual hg D 0 μ s T x p v q h l →
      (∀ t ∈ Icc s T, BoundedBy (x t) B) → (∀ t ∈ Icc s T, BoundedBy (p t) B) →
      ∀ t ∈ Icc s T, BoundedBy (x t) (layers K μ s T t) ∧
        BoundedBy (p t) (layers K μ s T t) := by
  let L := 2*μ^2 + 4*(‖D.Q‖^2+‖D.M‖^2+1)
  let N := (B*‖ones g‖)^2 + (B*‖ones g‖)^2
  let J := 40*N/μ
  let R := Real.sqrt ((4+2*L)*J) * Real.exp μ * Real.exp μ
  let A := smoothSize g R (Real.sqrt L * R)
  let K := max A (B*Real.exp (μ*2)+1)
  have hL : 0 ≤ L := by unfold L;positivity
  have hN : 0 ≤ N := by unfold N;positivity
  have hJ : 0 ≤ J := by unfold J;positivity
  refine ⟨K,lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro s T x p v q h l hx hp hr hx' hp' t ht
  have h₁ := (shell_pos μ s T t).le
  by_cases h₂ : s+2 ≤ t ∧ t+2 ≤ T
  · have hE : ∀ r ∈ Icc s T, pairSq (x r) (p r) ≤ N := fun r h =>
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hx' r h).norm_le 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hp' r h).norm_le 2)
    have hi := hb.inv_shell hC hμ h₀ hx hp (ht.1.trans ht.2) hr hE hN
    obtain ⟨h₃,h₄⟩ := hr.forces.local_sup hg hx hp hL hμ hJ h₂.1 h₂.2 hi
    have h₅ : layers A μ s T t ≤ layers K μ s T t :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) h₁
    exact ⟨h₃.mono h₅,h₄.mono h₅⟩
  have he : t-s ≤ 2 ∨ T-t ≤ 2 := by by_contra! hn;exact h₂ ⟨by linarith [hn.1],by linarith [hn.2]⟩
  have hh : B ≤ layers K μ s T t := by
    change B ≤ K * shell μ s T t
    rw [← mul_one B]
    exact (mul_le_mul_of_nonneg_left (shell_edge hμ he) hB).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
        (le_max_right _ _)) h₁)
  exact ⟨(hx' t ht).mono hh,(hp' t ht).mono hh⟩

end HeatSelection
