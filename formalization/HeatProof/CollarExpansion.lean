module

public import HeatProof.CollarPrimitive

/-!
# Products of expansions in powers spaced four degrees apart
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {ι : Type} {d M C k : ℝ} {n m : ℕ} {a b c e : ι → ℝ}
    {u v w h f j p q z y : ι → ℝ → ℝ}

structure First (d : ℝ) (n : ℕ) (u : ι → ℝ → ℝ) (a : ι → ℝ) : Prop where
  main : Coeff a
  err : Size d (n+4) (u-term a n)

structure Second (d : ℝ) (n : ℕ) (u : ι → ℝ → ℝ) (a b : ι → ℝ) : Prop where
  main : Coeff a
  next : Coeff b
  err : Size d (n+8) (u-term a n-term b (n+4))

theorem First.size (hu : First d n u a) (hd : d ≤ 1) : Size d n u := by
  simpa only [sub_add_cancel] using
    (hu.err.mono hd (Nat.le_add_right n 4)).add (hu.main.monomial d n)

theorem Second.first (hu : Second d n u a b) (hd : d ≤ 1) : First d n u a := by
  refine ⟨hu.main,?_⟩
  simpa only [sub_add_cancel] using
    (hu.err.mono hd (show n+4 ≤ n+8 by omega)).add (hu.next.monomial d (n+4))

theorem First.add (hu : First d n u a) (hv : First d n v b) :
    First d n (u+v) (a+b) := by
  refine ⟨hu.main.add hv.main,(hu.err.add hv.err).congr ?_⟩
  intro i t _
  simp only [Pi.add_apply,Pi.sub_apply,term]
  ring

theorem Second.add (hu : Second d n u a b) (hv : Second d n v c e) :
    Second d n (u+v) (a+c) (b+e) := by
  refine ⟨hu.main.add hv.main,hu.next.add hv.next,(hu.err.add hv.err).congr ?_⟩
  intro i t _
  simp only [Pi.add_apply,Pi.sub_apply,term]
  ring

theorem First.times (hu : First d n u a) (hb : Coeff b) :
    First d n (weight b u) (b*a) := by
  refine ⟨hb.mul hu.main,(hu.err.times hb).congr ?_⟩
  intro i t _
  simp only [Pi.mul_apply,Pi.sub_apply,weight,term]
  ring

theorem Second.times (hu : Second d n u a b) (hc : Coeff c) :
    Second d n (weight c u) (c*a) (c*b) := by
  refine ⟨hc.mul hu.main,hc.mul hu.next,(hu.err.times hc).congr ?_⟩
  intro i t _
  simp only [Pi.mul_apply,Pi.sub_apply,weight,term]
  ring

theorem First.mul (hu : First d n u a) (hv : First d m v c) (hd : d ≤ 1) :
    First d (n+m) (u*v) (a*c) := by
  have h₁ := hu.err.mul (hv.size hd)
  have h₂ := (hu.main.monomial d n).mul hv.err
  rw [show n+4+m = n+m+4 by omega] at h₁
  rw [show n+(m+4) = n+m+4 by omega] at h₂
  refine ⟨hu.main.mul hv.main,(h₁.add h₂).congr ?_⟩
  intro i t _
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,term,pow_add]
  ring

theorem Second.mul (hu : Second d n u a b) (hv : Second d m v c e) (hd : d ≤ 1) :
    Second d (n+m) (u*v) (a*c) (a*e+b*c) := by
  have h₁ := hu.err.mul ((hv.first hd).size hd)
  have h₂ := (hu.main.monomial d n).mul hv.err
  have h₃ := (hu.next.monomial d (n+4)).mul (hv.first hd).err
  rw [show n+8+m = n+m+8 by omega] at h₁
  rw [show n+(m+8) = n+m+8 by omega] at h₂
  rw [show n+4+(m+4) = n+m+8 by omega] at h₃
  refine ⟨hu.main.mul hv.main,(hu.main.mul hv.next).add (hu.next.mul hv.main),
    ((h₁.add h₂).add h₃).congr ?_⟩
  intro i t _
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,term,pow_add]
  ring

end HeatSelection.Cubic
