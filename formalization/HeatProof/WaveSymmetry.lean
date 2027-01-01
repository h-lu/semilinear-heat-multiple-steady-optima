module

public import HeatProof.SymmetricLimit

/-!
# Reflection of coupled responses at finite limiting frequency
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

theorem Oscillation.vanish (ho : Oscillation R ν Q x y v w) (hR : 0 < R)
    (hx : x R = 0) (hy : y R = 0) :
    ∀ t ∈ Icc 0 R, x t = 0 ∧ y t = 0 ∧ v t = 0 ∧ w t = 0 := by
  have he := ho.system hR.le
  have h (t) (ht : t ∈ Icc 0 R) : x t = 0 ∧ y t = 0 := by
    have hs := (he.order hR.le).1 ht (right_mem_Icc.mpr hR.le) ht.2
    dsimp at hs
    rw [hx,hy] at hs
    constructor <;> nlinarith [sq_nonneg (x t),sq_nonneg (y t)]
  have hv := ho.real.flat hR (fun t ht => (h t ht).1)
    (fun t ht => by simp [(h t ht).1,(h t ht).2])
  have hw := ho.imag.flat hR (fun t ht => (h t ht).2)
    (fun t ht => by simp [(h t ht).1,(h t ht).2])
  exact fun t ht => ⟨(h _ ht).1,(h _ ht).2,hv _ ht,hw _ ht⟩

theorem Joined.wave (hx : Joined R a x (fun t => Q t*x t-ν*y t) d₁)
    (hy : Joined R b y (fun t => Q t*y t+ν*x t) d₂)
    (hx' : WallLimit R V₁ d₁) (hy' : WallLimit R V₂ d₂)
    (hR : 0 < R) (hs : Reflected R Q) (hq : ∀ t ∈ Icc 0 R, 0 ≤ plus R Q t) :
    (PointData R a x (fun t => Q t*x t-ν*y t) (d₁ .right) ∧
      TraceLimit R V₁ (d₁ .right 0)) ∧
    (PointData R b y (fun t => Q t*y t+ν*x t) (d₂ .right) ∧
      TraceLimit R V₂ (d₂ .right 0)) := by
  have he : Oscillation R ν (face .right R Q)
      (fun t => face .left R x t-face .right R x t)
      (fun t => face .left R y t-face .right R y t)
      (fun t => d₁ .left t-d₁ .right t) (fun t => d₂ .left t-d₂ .right t) := by
    refine ⟨((hx.eqn .left).sub (hx.eqn .right)).congr ?_,
      ((hy.eqn .left).sub (hy.eqn .right)).congr ?_,
      by rw [hx.wall,hx.wall,sub_zero],by rw [hy.wall,hy.wall,sub_zero],hq⟩
    all_goals
      filter_upwards [dt_ae_closed 0 R] with t ht
      have h := hs ht
      unfold face at h ⊢
      dsimp only
      rw [h]
      ring
  have h := he.vanish hR (by simp) (by simp)
  exact ⟨hx.pair hx' hR (fun _ ht => sub_eq_zero.mp (h _ ht).1)
    (fun _ ht => sub_eq_zero.mp (h _ ht).2.2.1),
    hy.pair hy' hR (fun _ ht => sub_eq_zero.mp (h _ ht).2.1)
    (fun _ ht => sub_eq_zero.mp (h _ ht).2.2.2)⟩

end HeatSelection.Cubic
