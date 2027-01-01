module

public import HeatProof.ObservationMoments

/-!
# Extraction of the fifth and eleventh powers by fixed smooth probes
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

theorem triangular (n : ℕ) :
    ∃ ψ, Probe ψ ∧ momentOf ψ n = 1 ∧ ∀ m < n, momentOf ψ m = 0 := by
  induction n with
  | zero =>
    obtain ⟨ψ,h,h₀⟩ := probe_base
    exact ⟨ψ,h,h₀,fun _ hm => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨ψ,h,h₀,h₁⟩ := ih
    refine ⟨_,h.diff.scale (-((n:ℝ)+1)⁻¹),?_,?_⟩
    · rw [moment_scale,h.moment_deriv,Nat.add_sub_cancel,h₀,Nat.cast_add,Nat.cast_one]
      field_simp
    intro m hm
    rw [moment_scale,h.moment_deriv]
    cases m with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel,h₁ m (by omega),mul_zero,mul_zero]

theorem prescribe (n : ℕ) (f : ℕ → ℝ) :
    ∃ ψ, Probe ψ ∧ ∀ m ≤ n, momentOf ψ m = f m := by
  induction n with
  | zero =>
    obtain ⟨ψ,h,h₀⟩ := probe_base
    refine ⟨_,h.scale (f 0),?_⟩
    intro m hm
    rw [Nat.eq_zero_of_le_zero hm,moment_scale,h₀,mul_one]
  | succ n ih =>
    obtain ⟨ψ,h,hf⟩ := ih
    obtain ⟨φ,h',h₀,h₁⟩ := triangular (n+1)
    let c := f (n+1)-momentOf ψ (n+1)
    refine ⟨_,h.add (h'.scale c),?_⟩
    intro m hm
    rw [h.moment_add (h'.scale c),moment_scale]
    rcases hm.eq_or_lt with hm'|hm'
    · rw [hm',h₀,mul_one,add_sub_cancel]
    rw [h₁ m hm',mul_zero,add_zero,hf m (by omega)]

structure Extracts (n : ℕ) (ψ : ℝ → ℝ) : Prop extends Probe ψ where
  coeff : ∀ m ≤ 11, momentOf ψ m = if m = n then 1 else 0

theorem extract_exists (n : ℕ) : ∃ ψ, Extracts n ψ := by
  obtain ⟨ψ,h,hf⟩ := prescribe 11 (fun m => if m = n then 1 else 0)
  exact ⟨ψ,h,hf⟩

structure Kernels where
  fifth : ℝ → ℝ
  high : ℝ → ℝ
  low_spec : Extracts 5 fifth
  high_spec : Extracts 11 high

theorem kernels_exist : Nonempty Kernels := by
  obtain ⟨φ,hφ⟩ := extract_exists 5
  obtain ⟨ψ,hψ⟩ := extract_exists 11
  exact ⟨φ,ψ,hφ,hψ⟩

end HeatSelection.Cubic
