module

public import HeatProof.HalfUniqueness

/-!
# Symmetry follows from uniqueness and the transmission condition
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

def Reflected (R : ℝ) (u : ℝ → ℝ) :=
  EqOn (face .left R u) (face .right R u) (Icc 0 R)

structure PointData (R m : ℝ) (u f v : ℝ → ℝ) : Prop where
  symm : Reflected R u
  eqn : Equation 0 R (plus R u) v (plus R f)
  wall : plus R u 0 = 0
  flux : 2*v R = m

def TraceLimit (R : ℝ) (V : ℕ → ℝ → ℝ) (b : ℝ) :=
  ∀ i, Tendsto (fun n => inward i R (V n) 0) atTop (𝓝 b)

theorem TraceLimit.subseq (h : TraceLimit R V₁ b) (hσ : StrictMono σ) :
    TraceLimit R (V₁ ∘ σ) b := fun i => (h i).comp hσ.tendsto_atTop

theorem Joined.pair (hj : Joined R a u f d₁) (hw : WallLimit R V₁ d₁)
    (hR : 0 < R) (hs : Reflected R u) (h : EqOn (d₁ .left) (d₁ .right) (Icc 0 R)) :
    PointData R a u f (d₁ .right) ∧ TraceLimit R V₁ (d₁ .right 0) := by
  refine ⟨⟨hs,hj.eqn .right,hj.wall .right,?_⟩,?_⟩
  · rw [two_mul]
    simpa only [h (right_mem_Icc.mpr hR.le)] using hj.flux
  intro i
  cases i with
  | left =>
    rw [← h (left_mem_Icc.mpr hR.le)]
    exact hw .left
  | right => exact hw .right

theorem Joined.scalar (hj : Joined R a u f d₁) (hw : WallLimit R V₁ d₁)
    (hR : 0 < R)
    (hc : ∀ t ∈ Icc 0 R, 0 ≤ (minus R u t-plus R u t)*(minus R f t-plus R f t))
    (hf : ∀ t ∈ Icc 0 R, minus R u t = plus R u t → minus R f t = plus R f t) :
    PointData R a u f (d₁ .right) ∧ TraceLimit R V₁ (d₁ .right 0) := by
  have h := (hj.eqn .left).same (hj.eqn .right) hR
    ((hj.wall .left).trans (hj.wall .right).symm) (by simp) hc hf
  exact hj.pair hw hR h.1 h.2

theorem secant_pos (a b : ℝ) : 0 ≤ a^2+a*b+b^2 := by
  nlinarith [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]

theorem Joined.steady (hj : Joined R a u (fun t => u t^3) d₁) (hw : WallLimit R V₁ d₁)
    (hR : 0 < R) :
    PointData R a u (fun t => u t^3) (d₁ .right) ∧ TraceLimit R V₁ (d₁ .right 0) := by
  apply hj.scalar hw hR
  · intro t _
    change 0 ≤ (minus R u t-plus R u t)*(minus R u t^3-plus R u t^3)
    exact (mul_nonneg (sq_nonneg (minus R u t-plus R u t))
      (secant_pos (minus R u t) (plus R u t))).trans_eq (by ring)
  intro t _ ht
  exact congrArg (· ^ 3) ht

theorem PointData.arc (he : PointData R a u (fun t => u t^3) v) :
    Arc R (plus R u) v := ⟨he.eqn,he.wall⟩

end HeatSelection.Cubic
