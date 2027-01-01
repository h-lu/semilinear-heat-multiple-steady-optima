module

public import HeatProof.ResponseGap

/-!
# From matched full-interval fields to the scalar response test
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

theorem Reflected.potential (hu : Reflected R u) : Reflected R (fun t => 3*u t^2) :=
  fun _ ht => congrArg (fun r => 3*r^2) (hu ht)

theorem Reflected.source (hu : Reflected R u) (hx : Reflected R x) (hy : Reflected R y) :
    Reflected R (fun t => 6*u t*(x t^2+y t^2)) := by
  intro t ht
  change 6*face .left R u t*(face .left R x t^2+face .left R y t^2) =
    6*face .right R u t*(face .right R x t^2+face .right R y t^2)
  rw [hu ht,hx ht,hy ht]

theorem Joined.linear (hj : Joined R a j (fun t => 3*u t^2*j t+f t) d₁)
    (hw : WallLimit R V₁ d₁) (hR : 0 < R) (hs : Reflected R u) (hf : Reflected R f) :
    PointData R a j (fun t => 3*u t^2*j t+f t) (d₁ .right) ∧ TraceLimit R V₁ (d₁ .right 0) := by
  apply hj.scalar hw hR
  · intro t ht
    have h : minus R u t = plus R u t := hs ht
    have h' : minus R f t = plus R f t := hf ht
    change 0 ≤ (minus R j t-plus R j t)*(3*minus R u t^2*minus R j t+minus R f t-
      (3*plus R u t^2*plus R j t+plus R f t))
    rw [h,h']
    exact (mul_nonneg (show 0 ≤ 3*plus R u t^2 by positivity)
      (sq_nonneg (minus R j t-plus R j t))).trans_eq (by ring)
  intro t ht h
  change 3*face .left R u t^2*minus R j t+face .left R f t =
    3*face .right R u t^2*plus R j t+face .right R f t
  rw [hs ht,h,hf ht]

theorem Joined.tangent (hj : Joined R a j (fun t => 3*u t^2*j t) d₁)
    (hw : WallLimit R V₁ d₁) (hR : 0 < R) (hs : Reflected R u) :
    PointData R a j (fun t => 3*u t^2*j t) (d₁ .right) ∧ TraceLimit R V₁ (d₁ .right 0) := by
  have he : Joined R a j (fun t => 3*u t^2*j t+(0:ℝ)) d₁ := by simpa only [add_zero]
  simpa only [add_zero] using he.linear hw hR hs (fun _ _ => rfl)

theorem WaveLimit.strict (he : Matched R θ (plus R u) v) (hR : 0 < R)
    (ho : WaveLimit R ν (fun t => 3*u t^2) x y p q)
    (hj : PointData R 0 j (fun t => 3*u t^2*j t+6*u t*(x t^2+y t^2)) h) :
    θ*(3*v 0^2*h 0+6*v 0*(p 0^2+q 0^2)) < 1 :=
  he.response hR ho.osc ho.size hj.eqn hj.wall (by linarith only [hj.flux])

end HeatSelection.Cubic
