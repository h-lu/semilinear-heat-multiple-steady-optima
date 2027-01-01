module

public import HeatProof.TrialExterior

/-!
# Carrying both obstruction tests through the smooth target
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

theorem trial_collar (hs : Shrinking R ρ μ εₙ)
    (ha : ∀ n, Profile (X₁ n) (G₁ n) (U₁ n) (V₁ n))
    (hw : ∀ n, Profile (X₂ n) (G₂ n) (U₂ n) (V₂ n))
    (hf : ∀ n, (D₁ n).Fits mode (V₁ n) (V₂ n))
    (hu : FieldLimit (-R) R U₁ u) (hw' : FieldLimit (-R) R U₂ u)
    (hx : FieldLimit (-R) R (fun n => (D₁ n).x) x)
    (hy : FieldLimit (-R) R (fun n => (D₁ n).y) y)
    (hj : FieldLimit (-R) R (fun n => (D₁ n).j) j) :
    TwoSides R (width R) (fun n => (D₁ n).j) (fun i n => inward i R (D₁ n).h 0)
      (fun i n => (D₁ n).coefficient (V₁ n) (V₂ n) i) (fun _ => 1) := by
  have hR := (hs.valid 0).outer
  have hd := width_pos hR
  have hd' := width_one R
  have hl := width_le hR
  have hL : 2*(2*(2*width R)) ≤ R := by linarith only [width_small R,hR]
  intro i
  have h₁ n := (ha n).width_arc (hs.valid n).small i
  have h₂ n := (hw n).width_arc (hs.valid n).small i
  have h₀ n := (D₁ n).line.face_start i
  cases mode with
  | true =>
    refine (harmonic_collar hd hd' (hu.size i hl) h₁
      (fun n => (hf n).osc (hs.valid n) i) (hx.size i hL) (hy.size i hL)
      (hj.size i hl) (fun n => (hf n).forced (hs.valid n) i) h₀).congr ?_
    intro n
    have he : U₂ n = U₁ n ∧ V₂ n = V₁ n := hf n
    simp only [Trial.coefficient,he.2]
    ring
  | false =>
    refine (secant_collar hd hd' (hu.size i hl) h₁ (hw'.size i hl) h₂
      (hx.size i hl) (fun n => (hf n).still (hs.valid n) i)
      (fun n => (D₁ n).wave.real.face_start i) (hj.size i hl)
      (fun n => (hf n).static (hs.valid n) i) h₀).congr ?_
    intro n
    have he : (D₁ n).ν = 0 ∧ (D₁ n).y = 0 ∧ (D₁ n).q = 0 := hf n
    have hz : inward i R (D₁ n).q 0 = 0 := by rw [he.2.2];cases i <;> simp [inward]
    simp only [Trial.coefficient,hz]
    ring

theorem trial_coefficient (hv : TraceLimit R V₁ b) (hw : TraceLimit R V₂ b)
    (hp : TraceLimit R (fun n => (D₁ n).p) a)
    (hq : TraceLimit R (fun n => (D₁ n).q) c)
    (hh : TraceLimit R (fun n => (D₁ n).h) k) (i : Side) :
    Tendsto (fun n => (D₁ n).coefficient (V₁ n) (V₂ n) i) atTop
      (𝓝 (3*b^2*k + 6*b*(a^2+c^2))) := by
  rw [show 6*b = 2*(2*b+b) by ring]
  exact ((((hv i).pow 2).const_mul 3).mul (hh i)).add
    (((((hv i).const_mul 2).add (hw i)).const_mul 2).mul
      (((hp i).pow 2).add ((hq i).pow 2)))

end HeatSelection.Cubic
