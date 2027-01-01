module

public import HeatProof.LineBound

/-!
# Transforming a compactly supported state and adjoint together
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

def forwardR (hg : Allowed g) (D : Linearized P a b) (σ : ℝ) (x p v h : H g) :=
  v - h + D.Q x + (σ • x + feedbackMap hg p)

def backwardR (D : Linearized P a b) (σ : ℝ) (x p q l : H g) :=
  -q - l + D.Q p + (-σ • p - D.M x)

def pairSq (x p : H g) := ‖x‖^2+‖p‖^2

theorem pairSq_nonneg (x p : H g) : 0 ≤ pairSq x p := add_nonneg (sq_nonneg _) (sq_nonneg _)

def modesOf (s T ν : ℝ) (x p : Path g) : Modes g :=
  ((moment s T (cw ν) x,moment s T (sw ν) x),(moment s T (cw ν) p,moment s T (sw ν) p))

theorem residual_mem (hg : Allowed g) (D : Linearized P a b) (σ : ℝ)
    (hx : Derivatives s T x v h) (hp : Derivatives s T p q l) (ht : s ≤ T) :
    MemLp (fun t => forwardR hg D σ (x t) (p t) (v t) (h t)) 2 (dt s T) ∧
    MemLp (fun t => backwardR D σ (x t) (p t) (q t) (l t)) 2 (dt s T) := by
  have mx := dt_memLp (hx.primitive.continuous ht) 2
  have mp := dt_memLp (hp.primitive.continuous ht) 2
  exact ⟨((hx.1.sub hx.2.1).add (D.Q.comp_memLp' mx)).add
      ((mx.const_smul σ).add ((feedbackMap hg).comp_memLp' mp)),
    ((hp.1.neg.sub hp.2.1).add (D.Q.comp_memLp' mp)).add
      ((mp.const_smul (-σ)).sub (D.M.comp_memLp' mx))⟩

theorem time_coupling (hg : Allowed g) (D : Linearized P a b) (σ ν : ℝ)
    (hx : MemLp x 2 (dt s T)) (hp : MemLp p 2 (dt s T))
    (hf : MemLp F 2 (dt s T)) (hj : MemLp G 2 (dt s T)) :
    modesOf s T ν F G - coupling hg D σ (modesOf s T ν x p) =
    modesOf s T ν (fun t => F t - (σ • x t + feedbackMap hg (p t)))
      (fun t => G t - (-σ • p t - D.M (x t))) := by
  have h₁ : MemLp (fun t => σ • x t) 2 (dt s T) := hx.const_smul σ
  have h₂ : MemLp (fun t => -σ • p t) 2 (dt s T) := hp.const_smul (-σ)
  have h₃ : MemLp (fun t => feedbackMap hg (p t)) 2 (dt s T) := (feedbackMap hg).comp_memLp' hp
  have h₄ : MemLp (fun t => D.M (x t)) 2 (dt s T) := D.M.comp_memLp' hx
  have h₅ : MemLp (fun t => σ • x t + feedbackMap hg (p t)) 2 (dt s T) := h₁.add h₃
  have h₆ : MemLp (fun t => -σ • p t - D.M (x t)) 2 (dt s T) := h₂.sub h₄
  simp only [modesOf,coupling,moment_sub (cw_cont _) hf h₅,moment_sub (sw_cont _) hf h₅,
    moment_sub (cw_cont _) hj h₆,moment_sub (sw_cont _) hj h₆,
    moment_add (cw_cont _) h₁ h₃,moment_add (sw_cont _) h₁ h₃,
    moment_sub (cw_cont _) h₂ h₄,moment_sub (sw_cont _) h₂ h₄,
    moment_clm (cw_cont _) hx,moment_clm (sw_cont _) hx,
    moment_clm (cw_cont _) hp,moment_clm (sw_cont _) hp,moment_smul]
  rfl

theorem time_modes (hg : Allowed g) (D : Linearized P a b) (σ ν : ℝ)
    (hx : Derivatives s T x v h) (hp : Derivatives s T p q l) (ht : s ≤ T)
    (h₁ : x s = 0) (h₂ : x T = 0) (h₃ : p s = 0) (h₄ : p T = 0) :
    Pencil hg D σ ν (modesOf s T ν
      (fun t => forwardR hg D σ (x t) (p t) (v t) (h t))
      (fun t => backwardR D σ (x t) (p t) (q t) (l t))) (modesOf s T ν x p) := by
  obtain ⟨hf,hj⟩ := residual_mem hg D σ hx hp ht
  rw [Pencil,time_coupling _ _ _ _ (dt_memLp (hx.primitive.continuous ht) 2)
    (dt_memLp (hp.primitive.continuous ht) 2) hf hj]
  constructor
  · simpa only [one_mul] using! transform_graph (D := D) hx hg ht h₁ h₂ ν 1
      (fun t => forwardR hg D σ (x t) (p t) (v t) (h t) - (σ • x t + feedbackMap hg (p t))) (Eventually.of_forall fun t =>
      by simp [forwardR])
  exact neg_one_mul ν ▸ transform_graph (D := D) hp hg ht h₃ h₄ ν (-1) _
    (Eventually.of_forall fun t => by simp [backwardR])

end HeatSelection
