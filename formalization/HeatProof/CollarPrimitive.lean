module

public import HeatProof.CollarSize

/-!
# Integration of uniform power bounds and the explicit leading monomials
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {ι : Type} {d M C k : ℝ} {n m : ℕ} {a b c e : ι → ℝ}
    {u v w h f j p q z y : ι → ℝ → ℝ}

theorem Size.integrate (hf : Size d n f) (hu : ∀ i, Primitive 0 d (u i) (f i))
    (h₀ : ∀ i, u i 0 = 0) : Size d (n+1) u := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  intro i t ht
  rw [(hu i).2 t ht,h₀,zero_add]
  have hh := norm_integral_le_of_norm_le (μ := dt 0 t) (f := f i)
    (integrable_const (C*t^n)) (by
      filter_upwards [dt_ae_closed 0 t] with r hr
      rw [Real.norm_eq_abs]
      exact (h i r ⟨hr.1,hr.2.trans ht.2⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 _) hC))
  rw [Real.norm_eq_abs,integral_const,dt_univ ht.1,sub_zero,smul_eq_mul] at hh
  exact hh.trans_eq (by rw [pow_succ];ring)

theorem Size.primitive (hf : Size d n f) (hu : ∀ i, Primitive 0 d (u i) (f i)) :
    Size d (n+1) (fun i t => u i t-u i 0) := by
  refine hf.integrate ?_ (fun i => sub_self _)
  intro i
  refine ⟨(hu i).1,fun t ht => ?_⟩
  dsimp only
  rw [(hu i).2 t ht];ring

theorem Size.twice (hf : Size d n f) (hu : ∀ i, Equation 0 d (u i) (v i) (f i))
    (h₀ : ∀ i, u i 0 = 0) :
    Size d (n+2) (fun i t => u i t-v i 0*t) := by
  apply (hf.primitive (fun i => (hu i).second)).integrate _ (fun i => by simp [h₀])
  intro i
  have h := (hu i).first.sub ((primitive_one 0 d).const_mul (v i 0))
  simp only [mul_one] at h
  exact h

def anti (a : ι → ℝ) (n : ℕ) : ι → ℝ := fun i => a i/((n:ℝ)+1)

theorem Coeff.anti (ha : Coeff a) (n : ℕ) : Coeff (Cubic.anti a n) := by
  unfold Cubic.anti
  simpa only [div_eq_mul_inv,mul_comm] using ha.scale ((n:ℝ)+1)⁻¹

@[simp] theorem term_zero (a : ι → ℝ) (n : ℕ) (i : ι) : term a (n+1) i 0 = 0 := by
  simp [term]

theorem primitive_term (hd : 0 ≤ d) (a : ι → ℝ) (n : ℕ) (i : ι) :
    Primitive 0 d (term (anti a n) (n+1) i) (term a n i) := by
  apply Primitive.of_deriv_all (by unfold term;fun_prop) _ hd
  intro x
  have h := ((hasDerivAt_id' x).pow (n+1)).const_mul (anti a n i)
  simp only [Nat.add_sub_cancel,mul_one,Nat.cast_add,Nat.cast_one,anti] at h
  rw [show a i / ((n:ℝ)+1) * (((n:ℝ)+1) * x^n) = a i*x^n by field_simp] at h
  exact h

theorem primitive_data (hd : 0 ≤ d) (a : ι → ℝ) (i : ι) :
    Primitive 0 d (term a 1 i) (term a 0 i) := by
  have h := primitive_term hd a 0 i
  rw [show anti a 0 = a by ext; simp [anti]] at h
  exact h

end HeatSelection.Cubic
