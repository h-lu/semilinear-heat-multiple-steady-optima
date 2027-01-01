module

public import HeatProof.ReadingPair

/-!
# Joint range of actuator radius and observation scale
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

def width (R : ℝ) := min 1 (R/32)

theorem width_pos (hR : 0 < R) : 0 < width R := lt_min zero_lt_one (by positivity)

theorem width_one (R : ℝ) : width R ≤ 1 := min_le_left _ _

theorem width_small (R : ℝ) : width R ≤ R/32 := min_le_right _ _

structure Regime (R r M η : ℝ) : Prop where
  radius : 0 < r
  small : r ≤ R/2
  layer : 0 < η
  fit : 2*η ≤ width R
  gain : |M| *η ≤ 1

theorem Regime.outer (h : Regime R r M η) : 0 < R := by linarith [h.radius,h.small]

theorem Regime.geom (h : Regime R r M η) : Allowed (segment r R) :=
  allowed h.radius (h.small.trans_lt (half_lt_self h.outer))

theorem Regime.narrow (h : Regime R r M η) : η ≤ 1 := by
  linarith only [h.fit,width_one R]

theorem Regime.inside (h : Regime R r M η) : 2*η < R-r := by
  linarith only [width_small R,h.fit,h.small,h.outer]

theorem Regime.collar (h : Regime R r M η) : width R ≤ R-r := by
  linarith only [width_small R,h.small,h.outer]

theorem Regime.collar8 (h : Regime R r M η) : 2*(2*(2*width R)) ≤ R-r := by
  linarith only [width_small R,h.small,h.outer]

structure Shrinking (R : ℝ) (ρ μ ε : ℕ → ℝ) : Prop where
  valid : ∀ n, Regime R (ρ n) (μ n) (ε n)
  radius : Tendsto ρ atTop (𝓝 0)
  layer : Tendsto ε atTop (𝓝 0)

theorem Shrinking.subseq (hs : Shrinking R ρ μ εₙ) (hσ : StrictMono σ) :
    Shrinking R (ρ ∘ σ) (μ ∘ σ) (εₙ ∘ σ) :=
  ⟨fun n => hs.valid (σ n),hs.radius.comp hσ.tendsto_atTop,hs.layer.comp hσ.tendsto_atTop⟩

theorem width_le (hR : 0 < R) : width R ≤ R := by linarith only [width_small R,hR]

theorem TwoSides.limit (κ : Kernels) (hp : Shrinking R ρ μ εₙ)
    (hu : TwoSides R (width R) U₁ A₁ A₂ e)
    (hc : ∀ i, ContinuousOn (U₁ i) (Icc (-R) R))
    (he : Coeff e) (ht : Tendsto Θ atTop (𝓝 θ))
    (hb : ∀ i, Tendsto (A₂ i) atTop (𝓝 b)) :
    Tendsto (fun n => κ.reward R (εₙ n) (Θ n) (μ n) (U₁ n)) atTop (𝓝 (θ*b)) := by
  obtain ⟨T,hT⟩ := ht.abs.bddAbove_range
  obtain ⟨K,hK,h⟩ := hu.read κ T (width_le (hp.valid 0).outer) hc
  obtain ⟨C,hC,h'⟩ := he
  have hl := ht.mul (((hb .right).add (hb .left)).div_const 2)
  rw [show (b+b)/2=b by ring] at hl
  apply hl.congr_dist
  have hzero := hp.layer.const_mul (K*C)
  rw [mul_zero] at hzero
  apply squeeze_zero (fun _ => dist_nonneg) _ hzero
  intro n
  have hn := hp.valid n
  rw [dist_comm,Real.dist_eq]
  exact (h n (hT (mem_range_self n)) hn.layer hn.narrow hn.fit hn.gain).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h' n) hK) hn.layer.le)

end HeatSelection.Cubic
