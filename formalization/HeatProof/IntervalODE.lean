module

public import HeatProof.ScalarPrimitive

/-!
# Twice integrated equations with possible rough loads on a real segment
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}

structure Equation (a b : ℝ) (u v f : ℝ → ℝ) : Prop where
  first : Primitive a b u v
  second : Primitive a b v f

structure Ends (R : ℝ) (u v f : ℝ → ℝ) : Prop extends Equation (-R) R u v f where
  left : u (-R) = 0
  right : u R = 0

theorem Equation.cont (he : Equation a b u v f) (ha : a ≤ b) : ContinuousOn u (Icc a b) :=
  he.first.continuous ha

theorem Equation.slope (he : Equation a b u v f) (ha : a ≤ b) : ContinuousOn v (Icc a b) :=
  he.second.continuous ha

theorem Equation.restrict (he : Equation a b u v f) (hc : a ≤ c) (hd : d ≤ b) :
    Equation c d u v f := ⟨he.first.restrict hc hd,he.second.restrict hc hd⟩

theorem Equation.congr (he : Equation a b u v f) (hf : f =ᵐ[dt a b] j) :
    Equation a b u v j := ⟨he.first,he.second.congr hf⟩

theorem Equation.sub (he : Equation a b u v f) (he' : Equation a b w h j) :
    Equation a b (fun x => u x-w x) (fun x => v x-h x) (fun x => f x-j x) :=
  ⟨he.first.sub he'.first,he.second.sub he'.second⟩

theorem Equation.scale (he : Equation a b u v f) (c : ℝ) :
    Equation a b (fun x => c*u x) (fun x => c*v x) (fun x => c*f x) :=
  ⟨he.first.const_mul c,he.second.const_mul c⟩

theorem Equation.green (he : Equation a b u v f) (he' : Equation a b w h j) (ha : a ≤ b) :
    (∫ x, u x*j x ∂dt a b) - (∫ x, f x*w x ∂dt a b) =
      u b*h b - v b*w b - (u a*h a - v a*w a) := by
  linarith only [he.first.prod_change he'.second ha,he.second.prod_change he'.first ha]

theorem Ends.symm (he : Ends R u v f) (he' : Ends R w h j) (hR : 0 ≤ R) :
    (∫ x, u x*j x ∂dt (-R) R) = ∫ x, f x*w x ∂dt (-R) R := by
  have h := he.green he'.toEquation (neg_le_self hR)
  simp only [he.left,he.right,he'.left,he'.right,mul_zero,zero_mul,sub_self] at h
  exact sub_eq_zero.mp h

theorem Ends.solve (hf : Integrable f (dt (-R) R)) (hR : 0 < R) :
    ∃ u v, Ends R u v f := by
  let V (x : ℝ) := (0:ℝ) + ∫ t, f t ∂dt (-R) x
  let c := -(∫ t, V t ∂dt (-R) R)/(R-(-R))
  let W (x : ℝ) := c+∫ t, f t ∂dt (-R) x
  have hw : Primitive (-R) R W f := Primitive.integral hf c
  have ha := neg_le_self hR.le
  have hi : Integrable W (dt (-R) R) := (hw.continuous ha).integrableOn_Icc
  refine ⟨_,W,⟨Primitive.integral hi 0,hw⟩,?_,?_⟩
  · simp [dt]
  have hv : Integrable V (dt (-R) R) :=
    ((Primitive.integral hf 0).continuous ha).integrableOn_Icc
  have he : W = fun x => c+V x := by ext; simp [W,V]
  rw [zero_add,he,integral_add (integrable_const _) hv,integral_const,dt_univ ha,
    smul_eq_mul,mul_comm,show c * (R - -R) = _ from div_mul_cancel₀ _ (by linarith : R - -R ≠ 0),
    neg_add_cancel]

end HeatSelection.Cubic
