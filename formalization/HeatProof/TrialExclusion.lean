module

public import HeatProof.TrialReading

/-!
# Exclusion of normalized obstructions along limiting equal-cost profiles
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

theorem no_limit_trial (hs : Shrinking R ρ μ εₙ)
    (ha : ∀ n, Profile (X₁ n) (G₁ n) (U₁ n) (V₁ n))
    (hw : ∀ n, Profile (X₂ n) (G₂ n) (U₂ n) (V₂ n))
    (hf : ∀ n, (D₁ n).Fits mode (V₁ n) (V₂ n))
    (ht : Tendsto Θ atTop (𝓝 θ)) (he : Shape R θ u v)
    (hu : FieldLimit (-R) R U₁ u) (hw' : FieldLimit (-R) R U₂ u)
    (hv : TraceLimit R V₁ (v 0)) (hl : TraceLimit R V₂ (v 0))
    (ho : WaveLimit R ν (fun t => 3*u t^2) x y p q)
    (hx : FieldLimit (-R) R (fun n => (D₁ n).x) x)
    (hy : FieldLimit (-R) R (fun n => (D₁ n).y) y)
    (hp : TraceLimit R (fun n => (D₁ n).p) (p 0))
    (hq : TraceLimit R (fun n => (D₁ n).q) (q 0))
    (hj : FieldLimit (-R) R (fun n => (D₁ n).j) j)
    (hh : TraceLimit R (fun n => (D₁ n).h) (h 0))
    (hd : PointData R 0 j (fun t => 3*u t^2*j t+6*u t*(x t^2+y t^2)) h) : False := by
  have hR := (hs.valid 0).outer
  have hi := trial_collar hs ha hw hf hu hw' hx hy hj
  have hm := hi.limit κ hs hj.regular (Coeff.const 1) ht
    (trial_coefficient (D₁ := D₁) hv hl hp hq hh)
  have hn := obs_vanish hs.radius hR hu hj (fun n => (ha n).value)
    (fun n => (D₁ n).value) (2*β)
  have hb := le_of_tendsto_of_tendsto' (hn.const_add 1) hm (fun n => by
    rw [show ρ n*(2*β) = 2*ρ n*β by ring]
    exact (D₁ n).floor)
  rw [add_zero] at hb
  exact (ho.strict he.matched hR hd).not_ge hb

theorem no_trial (hs : Shrinking R ρ μ εₙ)
    (ha : ∀ n, Profile (X₁ n) (G₁ n) (U₁ n) (V₁ n))
    (hw : ∀ n, Profile (X₂ n) (G₂ n) (U₂ n) (V₂ n))
    (hf : ∀ n, (D₁ n).Fits mode (V₁ n) (V₂ n))
    (ht : Tendsto Θ atTop (𝓝 θ)) (he : Shape R θ u v)
    (hu : FieldLimit (-R) R U₁ u) (hw' : FieldLimit (-R) R U₂ u)
    (hv : TraceLimit R V₁ (v 0)) (hl : TraceLimit R V₂ (v 0)) : False := by
  obtain ⟨σ,hσ,ν,x,y,p,q,ho,hx,hy,hp,hq⟩ := wave_subseq hs.radius
    (fun n => (D₁ n).wave) (hu.secant hw') he.symm.potential (fun n => (D₁ n).norm)
  have hj := (hu.subseq hσ).load (hw'.subseq hσ) hx hy
  obtain ⟨ι,hι,j,h,hj',hd,hh⟩ := second_subseq (hs.subseq hσ)
    (fun n => (D₁ (σ n)).line) (hu.subseq hσ) hj he.symm
    (he.symm.source ho.symmX ho.symmY)
  have hi := hσ.comp hι
  exact no_limit_trial (hs.subseq hi) (fun n => ha (σ (ι n))) (fun n => hw (σ (ι n)))
    (D₁ := fun n => D₁ (σ (ι n))) (fun n => hf (σ (ι n))) (ht.comp hi.tendsto_atTop)
    he (hu.subseq hi) (hw'.subseq hi) (hv.subseq hi) (hl.subseq hi) ho
    (hx.subseq hι) (hy.subseq hι) (hp.subseq hι) (hq.subseq hι) hj' hh hd

end HeatSelection.Cubic
