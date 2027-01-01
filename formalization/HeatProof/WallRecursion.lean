module

public import HeatProof.JetMajorant

/-!
# Recursive solution of the exterior cubic heat equation in powers of wall distance
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {T D A E N : ℝ} {n m i k : ℕ} {U V : ℕ → ℝ → ℝ}

def divisor (n : ℕ) : ℝ := ((n:ℝ)+2)*(n+1)

theorem divisor_pos (n : ℕ) : 0 < divisor n := by unfold divisor;positivity

def evolve (b : ℝ → ℝ) (U : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => b
  | n+2 => fun t => (divisor n)⁻¹*(deriv (U n) t+tripleCoeff U n t)

def wallCoeff (b : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  Nat.strongRecOn (motive := fun _ => ℝ → ℝ) n
    (fun k f => evolve b (fun i => if hi : i < k then f i hi else 0) k)

theorem wallCoeff_step (b : ℝ → ℝ) (n : ℕ) :
    wallCoeff b n = evolve b (wallCoeff b) n := by
  have h : wallCoeff b n = evolve b (fun i => if i < n then wallCoeff b i else 0) n := by
    rw [wallCoeff,Nat.strongRecOn_eq]
    simp only [wallCoeff,dite_eq_ite]
  rw [h]
  match n with
  | 0 | 1 => rfl
  | n+2 =>
    have he := tripleCoeff_congr (n := n) (V := wallCoeff b)
      (U := fun i => if i < n+2 then wallCoeff b i else 0)
      (fun i hi => ite_eq_left (by omega))
    simp only [evolve,he,ite_eq_left (show n < n+2 by omega)]

theorem recursion_amp (hε : 0 < ε) (n : ℕ) :
    (divisor n)⁻¹*(amp ε n*rate ε n+((n:ℝ)+1)^2*(ε^2*amp ε n)) ≤ amp ε (n+2) := by
  rw [inv_mul_le_iff₀ (divisor_pos n)]
  unfold amp rate divisor
  rw [pow_add]
  have h₁ : 0 ≤ (4*ε)^n * ε^3 := by positivity
  have h₂ : 0 ≤ (4*ε)^n * ε^3 * (n:ℝ) := by positivity
  have h₃ : 0 ≤ (4*ε)^n * ε^3 * (n:ℝ)^2 := by positivity
  linarith only [h₁,h₂,h₃]

theorem JetBound.recurse (hε : 0 < ε)
    (hb : JetBound T (amp ε 1) (rate ε 1) f) (n : ℕ) :
    JetBound T (amp ε n) (rate ε n) (wallCoeff f n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [wallCoeff_step]
    match n with
    | 0 => exact JetBound.zero _ _ _ (amp_nonneg hε _) (rate_nonneg _ _)
    | 1 => exact hb
    | n+2 =>
      have hh := (ih n (by omega)).diff
      have ha := amp_nonneg hε n
      have hr := rate_nonneg ε n
      have hv : rate ε n ≤ rate ε (n+2) := by
        unfold rate
        gcongr
        omega
      have ht := (hh.mono le_rfl hv (by positivity) hr).add
        (triple_coeff hε (fun i hi => ih i (by omega)))
      have hd := divisor_pos n
      exact (ht.scale (inv_pos.mpr hd).le).mono (recursion_amp hε n) le_rfl
        (by positivity) (rate_nonneg _ _)

end HeatSelection.Cubic
