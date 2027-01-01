module

public import HeatProof.WeightUpper

/-!
# Unique continuation from the internal ball for either time direction
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace Carleman
variable {α τ s T c M L : ℝ} {y v h : Path g} {hg : Allowed g}

theorem incompatible {m : ℕ → ℝ} (hc : 0 < c) (hM : 0 ≤ M) {A B d : ℝ}
    (hA : 0 ≤ A) (hd : 0 < d)
    (hl : ∀ n : ℕ, d*m n ≤ m (n+1) ∧ 0 < m (n+1))
    (hu : ∀ n : ℕ, let τ : ℝ := ↑(n+1:ℕ)
      τ*(c*τ^2-M)*m (n+1) ≤ 4*(τ^2*A)*m n + τ^2*B*m (n+1)) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((4*A/d+B+M)/c)
  let r : ℝ := ↑(n+1:ℕ)
  have hr : 1 ≤ r := by unfold r;norm_cast;omega
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have h₁ : 4*A/d+B+M < r*c := (div_lt_iff₀ hc).mp (hn.trans (by unfold r;simp))
  obtain ⟨h₂,h₃⟩ := hl n
  have h₄ : c*r^3*m (n+1) ≤ (4*A/d+B+M)*(r^2*m (n+1)) := by
    have h₅ : 4*A*m n ≤ (4*A/d)*m (n+1) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hd]
      linarith only [mul_le_mul_of_nonneg_left h₂ hA]
    have h₆ : r ≤ r^2 := by nlinarith only [hr]
    have h₇ : r*(c*r^2-M)*m (n+1) ≤ 4*(r^2*A)*m n + r^2*B*m (n+1) := hu n
    linarith only [h₇,mul_le_mul_of_nonneg_left h₅ (sq_nonneg r),
      mul_le_mul_of_nonneg_right h₆ (mul_nonneg hM h₃.le)]
  linarith only [h₄,mul_lt_mul_of_pos_right h₁ (mul_pos (sq_pos_of_pos hr') h₃)]

theorem forward_zero (hg : Allowed g) (hy : Derivatives s T y v h) (ht : s < T)
    (hz : ∀ᵐ t ∂dt s T, cut (du_le_dx hg) (y t) = 0)
    (hv : ∀ᵐ t ∂dt s T, ∀ᵐ ξ ∂dx g, |(v t-h t) ξ| ≤ L * |y t ξ|) :
    EqOn y 0 (Icc s T) := by
  let χ (r : ℝ) := (r-s)*(T-r)
  let d (r : ℝ) := T-r-(r-s)
  have hχ : Continuous χ := by unfold χ;fun_prop
  have hd : Continuous d := by unfold d;fun_prop
  have he (t : ℝ) : HasDerivAt χ (d t) t := by
    convert ((hasDerivAt_id' t).sub_const s).mul ((hasDerivAt_id' t).const_sub T) using 1
    unfold d
    ring
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := s) (b := T)).exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨α,c,M,hα,hc,hM,hb⟩ := gain_bound hg
  have hy' := hy.primitive.continuous ht.le
  apply massN_zero (α := α) hχ (fun r hr =>
    (mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)).ne') hy' ht
  by_contra! h
  obtain ⟨δ,hδ,h₁⟩ := massN_lower hχ hy' h
  exact incompatible hc hM (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hδ h₁
    (massN_upper hg hα hb hy ht.le hz hv he hd (by simp [χ]) (by simp [χ]) hB)

theorem backward_zero (hg : Allowed g) (hy : Derivatives s T y v h) (ht : s < T)
    (hz : ∀ᵐ t ∂dt s T, cut (du_le_dx hg) (y t) = 0)
    (hv : ∀ᵐ t ∂dt s T, ∀ᵐ ξ ∂dx g, |(-v t-h t) ξ| ≤ L * |y t ξ|) :
    EqOn y 0 (Icc s T) := by
  have hm : MeasurePreserving (fun t => T+s-t) (dt s T) (dt s T) := by
    simpa using backwards_dt (T+s) s T
  have hr : Derivatives s T (backwards (T+s) y) (-(backwards (T+s) v)) (backwards (T+s) h) :=
    Derivatives.reverse (by simpa using hy)
  have he := forward_zero hg hr ht (hm.quasiMeasurePreserving.ae hz)
    (L := L) (hm.quasiMeasurePreserving.ae hv)
  intro r hr
  have hh := he (show T+s-r ∈ Icc s T from ⟨by linarith [hr.2],by linarith [hr.1]⟩)
  simpa only [backwards,sub_sub_cancel,Pi.zero_apply] using hh

end Carleman
end HeatSelection
