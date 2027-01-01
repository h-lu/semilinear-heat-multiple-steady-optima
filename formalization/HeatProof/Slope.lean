module

public import HeatProof.Repeat

/-!
# The upper bound on the correction from the infimum over all periods

Almost superadditivity is uniform in the length of the two pieces.
A comparison with repetitions of any fixed loop then removes the error per unit time.

-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

def reduced (P : Problem g) (T : ℝ) (x : H g) := value P T x - rho P*T

theorem Model.superadd (hp : Model P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      value P a 0 + value P b 0 - C ≤ value P (a+b) 0 := by
  obtain ⟨S,h₀,hS⟩ := hp.optimal_bound 0
  obtain ⟨K,hK,hl⟩ := hp.value_lipschitz S h₀
  refine ⟨K*S,mul_nonneg hK h₀,fun {a b} ha hb => ?_⟩
  obtain ⟨u,y,hy,he⟩ := hp.optimal_exists (add_nonneg ha hb) 0
  have ht := le_add_of_nonneg_right (a := a) hb
  have hs := hS (norm_zero.le) hy a ⟨ha,ht⟩
  have hv := hl hb (show ‖(0:H g)‖ ≤ S by simpa) hs
  rw [dist_zero_left] at hv
  have hi := (le_trans (le_abs_self _) hv).trans (mul_le_mul_of_nonneg_left hs hK)
  have hj := hy.split_value hp ⟨ha,ht⟩
  rw [add_sub_cancel_left] at hj
  linarith only [hi,hj,(hy.1.restrict hp.geometry ha ht).value_le hp]

theorem Model.superadd_nat (hp : Model P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 0 ≤ T → ∀ n : ℕ,
      n*(value P T 0-C) ≤ value P (n*T) 0 := by
  obtain ⟨C,h₀,h⟩ := hp.superadd
  refine ⟨C,h₀,fun {T} ht n => ?_⟩
  induction n with
  | zero => simp [value_zero_time]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    linarith only [h (mul_nonneg (Nat.cast_nonneg n) ht) ht,ih]

theorem Loop.value_upper (hy : Loop P L u y) (hp : Model P) :
    ∃ C : ℝ, ∀ {T : ℝ}, 0 ≤ T → value P T 0 ≤ cost P L u y / L * T + C := by
  obtain ⟨K,_,hl⟩ := hp.value_lipschitz ‖y 0‖ (norm_nonneg _)
  let J := cost P L u y
  refine ⟨2*J + K*‖y 0‖,fun {T} ht => ?_⟩
  let n := ⌈T/L⌉₊ + 1
  have hi : T ≤ n*L := (div_le_iff₀ hy.1).mp ((Nat.le_ceil _).trans (by
    exact_mod_cast Nat.le_succ ⌈T/L⌉₊))
  obtain ⟨v,z,hz,hz',hJ,_⟩ := hy.copies hp (Nat.succ_pos ⌈T/L⌉₊)
  have h₁ : value P (n*L) 0 - value P (n*L) (y 0) ≤ K*‖y 0‖ := by
    have h' := hl hz.1.le (show ‖(0:H g)‖ ≤ ‖y 0‖ by simp) le_rfl
    rw [dist_zero_left] at h'
    exact le_trans (le_abs_self _) h'
  have h₂ : value P (n*L) (y 0) ≤ n*J := by
    rw [← hz']
    exact (hz.2.1.value_le hp).trans hJ.le
  have h₃ : (n:ℝ) ≤ T/L + 2 := by
    unfold n
    rw [Nat.cast_succ]
    linarith only [Nat.ceil_lt_add_one (div_nonneg ht hy.1.le)]
  have h₄ : n*J ≤ J/L * T + 2*J := by
    apply (mul_le_mul_of_nonneg_right h₃ (hp.cost_nonneg _ _ _)).trans
    exact le_of_eq (by ring)
  change value P T 0 ≤ J/L * T + _
  linarith only [hp.value_mono ht hi 0,h₁,h₂,h₄]

theorem le_of_nat_bound {a b C : ℝ} (h : ∀ n : ℕ, n*a ≤ n*b+C) : a ≤ b := by
  by_contra! hb
  obtain ⟨n,hn⟩ := exists_nat_gt (C/(a-b))
  linarith only [(div_lt_iff₀ (sub_pos.mpr hb)).mp hn,h n]

theorem Model.upper_zero (hp : Model P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 0 ≤ T → reduced P T 0 ≤ C := by
  obtain ⟨C,h₀,h⟩ := hp.superadd_nat
  refine ⟨C,h₀,fun {T} ht => ?_⟩
  rcases ht.eq_or_lt with rfl | hT
  · simp [reduced,value_zero_time,h₀]
  suffices (value P T 0-C)/T ≤ rho P by
    unfold reduced
    linarith only [(div_le_iff₀ hT).mp this]
  apply hp.rho_glb.2
  rintro c ⟨L,u,y,hy,rfl⟩
  obtain ⟨B,hB⟩ := hy.value_upper hp
  apply (div_le_iff₀ hT).mpr
  refine le_of_nat_bound (C := B) fun n => ?_
  exact (h ht n).trans ((hB (mul_nonneg (Nat.cast_nonneg n) ht)).trans (le_of_eq (by ring)))

end HeatSelection
