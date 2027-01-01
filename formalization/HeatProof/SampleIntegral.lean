module

public import HeatProof.ObservationKernels

/-!
# Exact polynomial action of the two boundary observations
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

def sample (ψ : ℝ → ℝ) (η : ℝ) (u : ℝ → ℝ) := ∫ t, ψ t*u (η*t) ∂dt 1 2

def probeAt (ψ : ℝ → ℝ) (n : ℕ) (η : ℝ) (u : ℝ → ℝ) := sample ψ η u / η^n

theorem Probe.integrable (hψ : Probe ψ) (hη : 0 ≤ η) (hd : 2*η ≤ d)
    (hu : ContinuousOn u (Icc 0 d)) :
    Integrable (fun t => ψ t*u (η*t)) (dt 1 2) := by
  have h : ContinuousOn (fun t => ψ t*u (η*t)) (Icc (1:ℝ) 2) := by
    apply hψ.smooth.continuous.continuousOn.mul
    exact hu.comp (continuousOn_const.mul continuousOn_id) fun t ht =>
      ⟨mul_nonneg hη (zero_le_one.trans ht.1),
        (mul_le_mul_of_nonneg_left ht.2 hη).trans (by linarith only [hd])⟩
  exact h.integrableOn_Icc

theorem Probe.sample_add (hψ : Probe ψ) (η : ℝ) (hu : Continuous u) (hv : Continuous v) :
    sample ψ η (fun t => u t+v t) = sample ψ η u + sample ψ η v := by
  simp only [sample,mul_add]
  exact integral_add
    ((hψ.smooth.continuous.mul (hu.comp (continuous_const.mul continuous_id))).integrableOn_Icc)
    ((hψ.smooth.continuous.mul (hv.comp (continuous_const.mul continuous_id))).integrableOn_Icc)

theorem sample_power (ψ : ℝ → ℝ) (η c : ℝ) (n : ℕ) :
    sample ψ η (fun t => c*t^n) = (c*η^n)*momentOf ψ n := by
  rw [sample,momentOf,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

def oddPolynomial (a b c j e f t : ℝ) := a*t^1+b*t^3+c*t^5+j*t^7+e*t^9+f*t^11

theorem Probe.sample_poly (hψ : Probe ψ) (η a b c j e f : ℝ) :
    sample ψ η (oddPolynomial a b c j e f) =
      a*η^1*momentOf ψ 1 + b*η^3*momentOf ψ 3 + c*η^5*momentOf ψ 5 +
      j*η^7*momentOf ψ 7 + e*η^9*momentOf ψ 9 + f*η^11*momentOf ψ 11 := by
  unfold oddPolynomial
  repeat rw [hψ.sample_add η (by fun_prop) (by fun_prop)]
  simp only [sample_power]

theorem Extracts.on_poly (h : Extracts n ψ) (hn : n = 5 ∨ n = 11)
    (hη : 0 < η) (a b c j e f : ℝ) :
    probeAt ψ n η (oddPolynomial a b c j e f) = if n = 5 then c else f := by
  rw [probeAt,h.sample_poly,h.coeff 1 (by decide),h.coeff 3 (by decide),
    h.coeff 5 (by decide),h.coeff 7 (by decide),h.coeff 9 (by decide),h.coeff 11 le_rfl]
  rcases hn with rfl|rfl <;> norm_num <;> field_simp

end HeatSelection.Cubic
