module

public import HeatProof.CubicCollar

/-!
# Uniform remainder estimates on one boundary collar
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {ι : Type} {d M C k : ℝ} {n m : ℕ} {a b c e : ι → ℝ}
    {u v w h f j p q z y : ι → ℝ → ℝ}

/-- The index can range over controls, frequencies, or trajectories. -/
def Coeff (a : ι → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |a i| ≤ C

def Size (d : ℝ) (n : ℕ) (u : ι → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ Icc 0 d, |u i t| ≤ C*t^n

def term (a : ι → ℝ) (n : ℕ) (i : ι) (t : ℝ) := a i*t^n

def weight (a : ι → ℝ) (u : ι → ℝ → ℝ) (i : ι) (t : ℝ) := a i*u i t

theorem Coeff.const (k : ℝ) : Coeff (fun _ : ι => k) := ⟨|k|,abs_nonneg _,fun _ => le_rfl⟩

theorem Coeff.add (ha : Coeff a) (hb : Coeff b) : Coeff (a+b) := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  exact ⟨A+B,add_nonneg hA hB,fun i => (abs_add_le _ _).trans (add_le_add (ha i) (hb i))⟩

theorem Coeff.mul (ha : Coeff a) (hb : Coeff b) : Coeff (a*b) := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  refine ⟨A*B,mul_nonneg hA hB,fun i => ?_⟩
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (ha i) (hb i) (abs_nonneg _) hA

theorem Coeff.scale (ha : Coeff a) (k : ℝ) : Coeff (fun i => k*a i) :=
  (Coeff.const k).mul ha

theorem Coeff.monomial (ha : Coeff a) (d : ℝ) (n : ℕ) : Size d n (term a n) := by
  obtain ⟨A,hA,ha⟩ := ha
  refine ⟨A,hA,fun i t ht => ?_⟩
  rw [term,abs_mul,abs_pow,abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right (ha i) (pow_nonneg ht.1 _)

theorem Size.zero (ι : Type) (d : ℝ) (n : ℕ) :
    Size d n (0 : ι → ℝ → ℝ) := ⟨0,le_rfl,by simp⟩

theorem Size.of_bound (hM : 0 ≤ M) (h : ∀ i, ∀ t ∈ Icc 0 d, |u i t| ≤ M) :
    Size d 0 u := ⟨M,hM,by simpa using h⟩

theorem Size.mono (hu : Size d n u) (h : d ≤ 1) (hn : m ≤ n) : Size d m u := by
  obtain ⟨A,hA,ha⟩ := hu
  exact ⟨A,hA,fun i t ht => (ha i t ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht.1 (ht.2.trans h) hn) hA)⟩

theorem Size.congr (hu : Size d n u) (h : ∀ i, ∀ t ∈ Icc 0 d, u i t = v i t) :
    Size d n v := by
  obtain ⟨A,hA,ha⟩ := hu
  exact ⟨A,hA,fun i t ht => by rw [← h i t ht];exact ha i t ht⟩

theorem Size.add (hu : Size d n u) (hv : Size d n v) : Size d n (u+v) := by
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨B,hB,hb⟩ := hv
  refine ⟨A+B,add_nonneg hA hB,fun i t ht => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha i t ht) (hb i t ht))

theorem Size.mul (hu : Size d n u) (hv : Size d m v) : Size d (n+m) (u*v) := by
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨B,hB,hb⟩ := hv
  refine ⟨A*B,mul_nonneg hA hB,fun i t ht => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (ha i t ht) (hb i t ht) (abs_nonneg _) (mul_nonneg hA (pow_nonneg ht.1 _))

theorem Size.times (hu : Size d n u) (ha : Coeff a) : Size d n (weight a u) := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hu
  refine ⟨A*B,mul_nonneg hA hB,fun i t ht => ?_⟩
  rw [weight,abs_mul,mul_assoc]
  exact mul_le_mul (ha i) (hb i t ht) (abs_nonneg _) hA

theorem Size.scale (hu : Size d n u) (k : ℝ) :
    Size d n (fun i t => k*u i t) := hu.times (Coeff.const k)

end HeatSelection.Cubic
