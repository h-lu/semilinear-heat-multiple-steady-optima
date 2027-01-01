module

public import HeatProof.CollarExpansion

/-!
# Reading the fifth and eleventh spatial coefficients from the equation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {ι : Type} {d M C k : ℝ} {n m : ℕ} {a b c e : ι → ℝ}
    {u v w h f j p q z y : ι → ℝ → ℝ}

theorem First.state {v : ι → ℝ → ℝ} (hf : Size d 3 f)
    (ha : Coeff a) (hu : ∀ i, Equation 0 d (u i) (v i) (f i))
    (h₀ : ∀ i, u i 0 = 0) (h₁ : ∀ i, v i 0 = a i) : First d 1 u a := by
  refine ⟨ha,(hf.twice hu h₀).congr ?_⟩
  intro i t _
  simp only [term,Pi.sub_apply,pow_one,h₁]

theorem monomial (hd : 0 ≤ d) (a : ι → ℝ) (n : ℕ) (i : ι) :
    Equation 0 d (term (anti (anti a n) (n+1)) (n+2) i) (term (anti a n) (n+1) i)
      (term a n i) :=
  ⟨primitive_term hd _ _ _,primitive_term hd _ _ _⟩

theorem Second.state (hd : 0 ≤ d) (hf : First d 3 f b)
    (ha : Coeff a) (hu : ∀ i, Equation 0 d (u i) (v i) (f i))
    (h₀ : ∀ i, u i 0 = 0) (h₁ : ∀ i, v i 0 = a i) :
    Second d 1 u a (anti (anti b 3) 4) := by
  have he i := (hu i).sub (monomial hd b 3 i)
  refine ⟨ha,(hf.main.anti 3).anti 4,(hf.err.twice he (fun i => by simp [h₀])).congr ?_⟩
  intro i t _
  simp only [term,Pi.sub_apply,pow_one,h₁]
  norm_num
  ring

/-- The factor in the remainder will be cubic in the size of a small steady control. -/
def Collar (d : ℝ) (u : ι → ℝ → ℝ) (a b c : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∃ B : ℝ, ∀ t ∈ Icc 0 d,
    |u i t - a i*t - b i/20*t^5 - B*t^9| ≤ C * |c i| * t^13

theorem power_bound {u v : ℝ → ℝ} (hu : Primitive 0 d u v) (hC : 0 ≤ C)
    (hv : ∀ t ∈ Icc 0 d, |v t| ≤ C*t^n) (t) (ht : t ∈ Icc 0 d) :
    |u t-u 0| ≤ C*t^(n+1) := by
  have hh := norm_integral_le_of_norm_le (μ := dt 0 t) (f := v)
    (integrable_const (C*t^n)) (by
      filter_upwards [dt_ae_closed 0 t] with r hr
      rw [Real.norm_eq_abs]
      exact (hv r ⟨hr.1,hr.2.trans ht.2⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 _) hC))
  rw [Real.norm_eq_abs,integral_const,dt_univ ht.1,sub_zero,smul_eq_mul] at hh
  rw [hu.2 t ht,add_sub_cancel_left]
  exact hh.trans_eq (by rw [pow_succ];ring)

theorem Second.collar (hf : Second d 3 f b e) (hd : 0 ≤ d) (c : ι → ℝ)
    (hu : ∀ i, Equation 0 d (u i) (v i) (weight c f i))
    (h₀ : ∀ i, u i 0 = 0) (h₁ : ∀ i, v i 0 = a i) :
    Collar d u a (c*b) c := by
  let g := f-term b 3-term e 7
  obtain ⟨C,hC,h⟩ := hf.err
  refine ⟨C,hC,?_⟩
  intro i
  refine ⟨c i*anti (anti e 7) 8 i,?_⟩
  have hsize : ∀ t ∈ Icc 0 d, |weight c g i t| ≤ C*|c i| * t^11 := by
    intro t ht
    rw [weight,abs_mul,mul_right_comm]
    exact (mul_comm _ _).le.trans
      (mul_le_mul_of_nonneg_right (h i t ht) (abs_nonneg _))
  have he := ((hu i).sub ((monomial hd b 3 i).scale (c i))).sub
    ((monomial hd e 7 i).scale (c i))
  have hj := he.congr (j := weight c g i) (Eventually.of_forall fun x => by
    simp only [g,Pi.sub_apply,weight]
    ring)
  have hb := power_bound hj.second (mul_nonneg hC (abs_nonneg _)) hsize
  let z := v i 0 - c i * term (anti b 3) 4 i 0 - c i * term (anti e 7) 8 i 0
  have hv := hj.first.sub ((primitive_one 0 d).const_mul z)
  simp only [mul_one] at hv
  intro t ht
  have hh := power_bound hv (mul_nonneg hC (abs_nonneg _)) hb t ht
  convert hh using 1
  simp only [Pi.mul_apply,Pi.sub_apply,term,anti,h₀,h₁,z]
  norm_num
  congr 1
  ring

end HeatSelection.Cubic
