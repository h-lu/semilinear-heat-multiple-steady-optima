module

public import HeatProof.HarmonicCollar
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Smooth measurements with prescribed polynomial moments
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

structure Probe (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  supp : tsupport ψ ⊆ Ioo (1:ℝ) 2

def momentOf (ψ : ℝ → ℝ) (n : ℕ) := ∫ t, ψ t*t^n ∂dt 1 2

theorem Probe.vanish (h : Probe ψ) (hs : s ∉ Ioo (1:ℝ) 2) : ψ s = 0 :=
  image_eq_zero_of_notMem_tsupport (mt (@h.supp s) hs)

theorem Probe.scale (h : Probe ψ) (k : ℝ) : Probe (fun t => k*ψ t) :=
  ⟨contDiff_const.mul h.smooth,(tsupport_mul_subset_right (f := fun _ => k) (g := ψ)).trans h.supp⟩

theorem Probe.add (h : Probe ψ) (h' : Probe φ) : Probe (fun t => ψ t+φ t) :=
  ⟨h.smooth.add h'.smooth,(tsupport_add _ _).trans (union_subset h.supp h'.supp)⟩

theorem Probe.diff (h : Probe ψ) : Probe (deriv ψ) :=
  ⟨h.smooth.deriv' (n := ∞),tsupport_deriv_subset.trans h.supp⟩

theorem moment_scale (k : ℝ) (ψ : ℝ → ℝ) (n : ℕ) :
    momentOf (fun t => k*ψ t) n = k*momentOf ψ n := by
  simp only [momentOf,mul_assoc,integral_const_mul]

theorem Probe.moment_add (h : Probe ψ) (h' : Probe φ) (n : ℕ) :
    momentOf (fun t => ψ t+φ t) n = momentOf ψ n + momentOf φ n := by
  simp only [momentOf,add_mul]
  exact integral_add ((h.smooth.continuous.mul (continuous_id.pow n)).integrableOn_Icc)
    ((h'.smooth.continuous.mul (continuous_id.pow n)).integrableOn_Icc)

theorem Probe.moment_deriv (h : Probe ψ) (n : ℕ) :
    momentOf (deriv ψ) n = -(n:ℝ)*momentOf ψ (n-1) := by
  have h₁ : Primitive 1 2 ψ (deriv ψ) :=
    Primitive.of_deriv_all h.diff.smooth.continuous
      (fun t => (h.smooth.differentiable (by simp) t).hasDerivAt) one_le_two
  have h₂ : Primitive 1 2 (fun t : ℝ => t^n) (fun t => (n:ℝ)*t^(n-1)) := by
    refine Primitive.of_deriv_all (by fun_prop) (fun t => ?_) one_le_two
    have h := (hasDerivAt_id' t).pow n
    rw [mul_one] at h
    exact h
  have h₃ := h₁.prod_change h₂ one_le_two
  simp only [h.vanish (s := 1) (by simp),h.vanish (s := 2) (by simp),zero_mul,sub_zero] at h₃
  simp_rw [mul_left_comm (ψ _) (n:ℝ),integral_const_mul] at h₃
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h₃

theorem probe_base : ∃ ψ, Probe ψ ∧ momentOf ψ 0 = 1 := by
  let f : ContDiffBump (3/2:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  have h : Probe (f.normed volume) := by
    refine ⟨f.contDiff_normed,?_⟩
    rw [f.tsupport_normed_eq]
    intro t ht
    rw [Metric.mem_closedBall,Real.dist_eq] at ht
    change |t-3/2| ≤ 1/4 at ht
    exact ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩
  refine ⟨_,h,?_⟩
  simp only [momentOf,pow_zero,mul_one,dt]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    h.vanish (fun hx' => hx (Ioo_subset_Icc_self hx')))]
  exact f.integral_normed

end HeatSelection.Cubic
