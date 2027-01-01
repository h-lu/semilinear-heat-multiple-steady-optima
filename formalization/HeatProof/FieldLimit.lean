module

public import HeatProof.LineCompact

/-!
# Bounded convergence of scalar fields on a closed interval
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

structure FieldLimit (a b : ℝ) (U : ℕ → ℝ → ℝ) (u : ℝ → ℝ) : Prop where
  regular : ∀ n, ContinuousOn (U n) (Icc a b)
  cont : ContinuousOn u (Icc a b)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n t, t ∈ Icc a b → |U n t| ≤ C
  atPoint : ∀ t ∈ Icc a b, Tendsto (fun n => U n t) atTop (𝓝 (u t))

theorem field_subseq (hR : 0 < R) (h : ∀ n, ControlBound R C (U₁ n)) :
    ∃ u, ∃ σ : ℕ → ℕ, StrictMono σ ∧ FieldLimit (-R) R (U₁ ∘ σ) u := by
  obtain ⟨u,hu,σ,hσ,hl⟩ := ControlBound.subseq hR h
  exact ⟨u,σ,hσ,fun n => (h _).cont,hu,⟨|2*R*C|,abs_nonneg _,fun n t ht =>
    ((h _).sup t ht).trans (le_abs_self _)⟩,hl⟩

theorem FieldLimit.subseq (hu : FieldLimit a b U₁ u) (hσ : StrictMono σ) :
    FieldLimit a b (U₁ ∘ σ) u := by
  obtain ⟨C,hC,h⟩ := hu.bound
  exact ⟨fun n => hu.regular _,hu.cont,⟨C,hC,fun n => h _⟩,
    fun t ht => (hu.atPoint _ ht).comp hσ.tendsto_atTop⟩

theorem FieldLimit.const (a b c : ℝ) :
    FieldLimit a b (fun _ _ => c) (fun _ => c) :=
  ⟨fun _ => continuousOn_const,continuousOn_const,
    ⟨|c|,abs_nonneg _,fun _ _ _ => le_rfl⟩,fun _ _ => tendsto_const_nhds⟩

theorem FieldLimit.scale (a b : ℝ) (h : Tendsto ρ atTop (𝓝 c)) :
    FieldLimit a b (fun n _ => ρ n) (fun _ => c) := by
  obtain ⟨K,hK⟩ := h.abs.bddAbove_range
  exact ⟨fun _ => continuousOn_const,continuousOn_const,⟨|K|,abs_nonneg _,fun n _ _ =>
    (hK (mem_range_self n)).trans (le_abs_self _)⟩,fun _ _ => h⟩

theorem FieldLimit.mul (hu : FieldLimit a b U₁ u) (hv : FieldLimit a b V₁ v) :
    FieldLimit a b (fun n t => U₁ n t*V₁ n t) (fun t => u t*v t) := by
  obtain ⟨C,hC,h⟩ := hu.bound
  obtain ⟨D,hD,h'⟩ := hv.bound
  refine ⟨fun n => (hu.regular n).mul (hv.regular n),hu.cont.mul hv.cont,
    ⟨C*D,by positivity,fun n t ht => ?_⟩,fun _ ht => (hu.atPoint _ ht).mul (hv.atPoint _ ht)⟩
  rw [abs_mul]
  exact mul_le_mul (h n t ht) (h' n t ht) (abs_nonneg _) hC

theorem FieldLimit.pow (hu : FieldLimit a b U₁ u) (k : ℕ) :
    FieldLimit a b (fun n t => U₁ n t^k) (fun t => u t^k) := by
  obtain ⟨C,hC,h⟩ := hu.bound
  refine ⟨fun n => (hu.regular n).pow _,hu.cont.pow _,
    ⟨C^k,by positivity,fun n t ht => ?_⟩,fun _ ht => (hu.atPoint _ ht).pow _⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h n t ht) _

theorem FieldLimit.add (hu : FieldLimit a b U₁ u) (hv : FieldLimit a b V₁ v) :
    FieldLimit a b (fun n t => U₁ n t+V₁ n t) (fun t => u t+v t) := by
  obtain ⟨C,hC,h⟩ := hu.bound
  obtain ⟨D,hD,h'⟩ := hv.bound
  exact ⟨fun n => (hu.regular n).add (hv.regular n),hu.cont.add hv.cont,
    ⟨C+D,by positivity,fun n t ht => (abs_add_le _ _).trans
      (add_le_add (h n t ht) (h' n t ht))⟩,fun _ ht => (hu.atPoint _ ht).add (hv.atPoint _ ht)⟩

theorem FieldLimit.sub (hu : FieldLimit a b U₁ u) (hv : FieldLimit a b V₁ v) :
    FieldLimit a b (fun n t => U₁ n t-V₁ n t) (fun t => u t-v t) := by
  obtain ⟨C,hC,h⟩ := hu.bound
  obtain ⟨D,hD,h'⟩ := hv.bound
  exact ⟨fun n => (hu.regular n).sub (hv.regular n),hu.cont.sub hv.cont,
    ⟨C+D,by positivity,fun n t ht => (abs_sub _ _).trans
      (add_le_add (h n t ht) (h' n t ht))⟩,fun _ ht => (hu.atPoint _ ht).sub (hv.atPoint _ ht)⟩

end HeatSelection.Cubic
