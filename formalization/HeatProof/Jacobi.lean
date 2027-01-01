module

public import HeatProof.OscillationLower

/-!
# Explicit first and second variations of the limiting cubic arc
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}

def jac (u v : ℝ → ℝ) (t : ℝ) := (2*v 0)⁻¹*(u t+t*v t)

def jacSlope (u v : ℝ → ℝ) (t : ℝ) := (2*v 0)⁻¹*(2*v t+t*u t^3)

def jacTwo (u v : ℝ → ℝ) (t : ℝ) := (2*v 0)⁻¹*(t*jacSlope u v t-jac u v t)

def jacTwoSlope (u v : ℝ → ℝ) (t : ℝ) := (2*v 0)⁻¹*(t*(3*u t^2*jac u v t))

theorem Arc.jacobi (he : Arc R u v) (hR : 0 ≤ R) :
    Equation 0 R (jac u v) (jacSlope u v) (fun t => 3*u t^2*jac u v t) := by
  have h := primitive_one 0 R
  have hu := (he.first.prod he.first hR).prod he.first hR
  have hk : Primitive 0 R (fun t => u t^3) (fun t => 3*u t^2*v t) := by
    simp only [pow_succ,pow_zero,one_mul]
    exact hu.congr (Eventually.of_forall fun t => by ring)
  unfold jac jacSlope
  exact ⟨((he.first.add (h.prod he.second hR)).const_mul _).congr
    (Eventually.of_forall fun t => by ring),
    (((he.second.const_mul 2).add (h.prod hk hR)).const_mul _).congr
    (Eventually.of_forall fun t => by ring)⟩

theorem Arc.jacobi_two (he : Arc R u v) (hR : 0 ≤ R) (hb : 0 < v 0) :
    Equation 0 R (jacTwo u v) (jacTwoSlope u v)
      (fun t => 3*u t^2*jacTwo u v t+6*u t*jac u v t^2) := by
  have h := primitive_one 0 R
  have hj := he.jacobi hR
  have hk : Primitive 0 R (fun t => 3*u t^2) (fun t => 6*u t*v t) := by
    simp only [sq]
    exact ((he.first.prod he.first hR).const_mul _).congr
      (Eventually.of_forall fun t => by ring)
  unfold jacTwo jacTwoSlope
  refine ⟨(((h.prod hj.second hR).sub hj.first).const_mul _).congr
    (Eventually.of_forall fun t => ?_),
    ((h.prod (hk.prod hj.first hR) hR).const_mul _).congr
    (Eventually.of_forall fun t => ?_)⟩
  · simp only [Pi.sub_apply]
    ring
  unfold jac
  field_simp
  ring

theorem Arc.jac_zero (he : Arc R u v) : jac u v 0 = 0 := by simp [jac,he.wall]

theorem jacSlope_zero (u : ℝ → ℝ) (hb : 0 < v 0) :
    jacSlope u v 0 = 1 := by rw [jacSlope,zero_mul,add_zero,inv_mul_cancel₀ (by positivity : 2*v 0 ≠ 0)]

theorem Arc.jacTwo_zero (he : Arc R u v) : jacTwo u v 0 = 0 := by
  simp [jacTwo,he.jac_zero]

theorem jacTwoSlope_zero (u v : ℝ → ℝ) : jacTwoSlope u v 0 = 0 := by simp [jacTwoSlope]

end HeatSelection.Cubic
