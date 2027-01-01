module

public import HeatProof.ExteriorEquation

/-!
# Exact transmission law as the control support shrinks
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {n m : ℕ} {ψ φ : ℝ → ℝ}
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}
variable {A B Z H₁ H₂ J : H (segment r R)} {F G I : U (segment r R)}
    {P : Problem (segment r R)} {hp : Model P}
    {D : Linearized (κ.problem R r β θ M η) A B}
variable {x Q : ℝ → ℝ}
variable {ρ e σ' τ : ℕ → ℝ} {σ ι : ℕ → ℕ} {U₁ U₂ V₁ V₂ : ℕ → ℝ → ℝ}
variable {i : Side} {d₁ d₂ : Side → ℝ → ℝ} {g₁ g₂ : ℕ → ℝ → ℝ}

structure Joined (R m : ℝ) (u f : ℝ → ℝ) (D : Side → ℝ → ℝ) : Prop where
  eqn : ∀ i, Equation 0 R (face i R u) (D i) (face i R f)
  wall : ∀ i, face i R u 0 = 0
  flux : D .left R + D .right R = m

def WallLimit (R : ℝ) (V : ℕ → ℝ → ℝ) (D : Side → ℝ → ℝ) :=
  ∀ i, Tendsto (fun n => inward i R (V n) 0) atTop (𝓝 (D i 0))

theorem WallLimit.subseq (h : WallLimit R V₁ d₁) (hσ : StrictMono σ) :
    WallLimit R (V₁ ∘ σ) d₁ := fun i => (h i).comp hσ.tendsto_atTop

theorem point_load {G₁ : ∀ n, U (segment (ρ n) R)}
    (hr : Tendsto ρ atTop (𝓝 0))
    (he : ∀ n, Line (G₁ n) (U₁ n) (V₁ n) (U₂ n))
    (hu : FieldLimit (-R) R U₁ u) (hf : FieldLimit (-R) R U₂ f)
    (hm : Tendsto (fun n => mass (G₁ n)) atTop (𝓝 a)) :
    ∃ D, Joined R a u f D ∧ WallLimit R V₁ D := by
  have hR := (he 0).positive
  have h (i : Side) : ∃ v, Equation 0 R (face i R u) v (face i R f) ∧
      Tendsto (fun n => inward i R (V₁ n) 0) atTop (𝓝 (v 0)) := by
    apply exterior_limit hR (hu.face_limit i) (hf.face_limit i)
    intro t ht
    filter_upwards [hr.eventually (gt_mem_nhds (sub_pos.mpr ht.2))] with n hn
    exact (he n).exterior i (by linarith)
  choose D hD hL using h
  refine ⟨D,⟨hD,fun i => ?_,?_⟩,hL⟩
  · apply tendsto_nhds_unique ((hu.face_limit i).atPoint 0 (left_mem_Icc.mpr hR.le))
    exact tendsto_const_nhds.congr fun n => ((he n).face_start i).symm
  have h₁ := (hD .left).second.change hR.le
  have h₂ := (hD .right).second.change hR.le
  have ht := ((hL .left).add (hL .right)).add (hf.integral le_rfl le_rfl)
  have h₃ := tendsto_nhds_unique ht (hm.congr fun n => (he n).split.symm)
  linarith only [h₁,h₂,h₃,face_split hR.le hf.cont]

end HeatSelection.Cubic
