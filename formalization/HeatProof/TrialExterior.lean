module

public import HeatProof.TrialLimit

/-!
# The two exact exterior equations and their boundary coefficients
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
variable {G₁ G₂ : ∀ n, U (segment (ρ n) R)} {QQ : ℕ → ℝ → ℝ}
variable {T : ℝ} {εₙ μ Θ : ℕ → ℝ} {A₁ A₂ : Side → ℕ → ℝ} {θ₀ : ℝ}
variable {X₁ X₂ : ∀ n, H (segment (ρ n) R)}
variable {Y₁ Y₂ W₁ W₂ J₁ P₁ : ℕ → ℝ → ℝ} {mode : Bool}
    {D₁ : ∀ n, Trial κ β (Θ n) (μ n) (εₙ n) (X₁ n) (U₁ n) (U₂ n)}

def Trial.Fits (L : Trial κ β θ M η A u w) (mode : Bool) (v h : ℝ → ℝ) :=
  if mode then w = u ∧ h = v else L.ν = 0 ∧ L.y = 0 ∧ L.q = 0

def Trial.coefficient (L : Trial κ β θ M η A u w) (v h : ℝ → ℝ) (i : Side) :=
  3*inward i R v 0^2*inward i R L.h 0 +
    2*(2*inward i R v 0+inward i R h 0)*(inward i R L.p 0^2+inward i R L.q 0^2)

variable {L' : Trial κ β θ M η A u w}

theorem Trial.Fits.osc (hf : L'.Fits true v h) (hr : Regime R r M η) (i : Side) :
    Oscillation (2*(2*(2*width R))) L'.ν (fun t => 3*face i R u t^2)
      (face i R L'.x) (face i R L'.y) (inward i R L'.p) (inward i R L'.q) := by
  have h : w = u := (show w = u ∧ h = v from hf).1
  subst w
  have he := L'.wave.osc i hr.collar8
  rw [secQ_same] at he
  exact he

theorem Trial.Fits.forced (hf : L'.Fits true v h) (hr : Regime R r M η) (i : Side) :
    Equation 0 (width R) (face i R L'.j) (inward i R L'.h)
      (fun t => 3*face i R u t^2*face i R L'.j t +
      6*face i R u t*(face i R L'.x t^2+face i R L'.y t^2)) := by
  have hh : w = u := (show w = u ∧ h = v from hf).1
  subst w
  have he := L'.line.exterior i hr.collar
  rw [secondLoad_same] at he
  exact he

theorem Trial.Fits.still (hf : L'.Fits false v h) (hr : Regime R r M η) (i : Side) :
    Equation 0 (width R) (face i R L'.x) (inward i R L'.p)
      (fun t => (face i R w t^2+face i R w t*face i R u t+face i R u t^2)*face i R L'.x t) := by
  have hh : L'.ν = 0 ∧ L'.y = 0 ∧ L'.q = 0 := hf
  have he := L'.wave.real.exterior i hr.collar
  simp only [hh.1,zero_mul,sub_zero] at he
  exact he

theorem Trial.Fits.static (hf : L'.Fits false v h) (hr : Regime R r M η) (i : Side) :
    Equation 0 (width R) (face i R L'.j) (inward i R L'.h)
      (fun t => 3*face i R u t^2*face i R L'.j t +
      2*(2*face i R u t+face i R w t)*face i R L'.x t^2) := by
  have hh : L'.ν = 0 ∧ L'.y = 0 ∧ L'.q = 0 := hf
  have he := L'.line.exterior i hr.collar
  rw [hh.2.1,secondLoad_zero] at he
  exact he

end HeatSelection.Cubic
