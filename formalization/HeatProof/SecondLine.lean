module

public import HeatProof.TiedSubsequence

/-!
# The actual second state variation paired with the optimal steady adjoint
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
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}
variable {A B Z H₁ H₂ J : H (segment r R)} {F G I : U (segment r R)}
    {P : Problem (segment r R)} {hp : Model P}
    {D : Linearized (κ.problem R r β θ M η) A B}
variable {x Q : ℝ → ℝ}
variable {p₁ p₂ w₁ w₂ : ℝ → ℝ}

def secQ (u w : ℝ → ℝ) (t : ℝ) := w t^2+w t*u t+u t^2
def secondLoad (u w x y : ℝ → ℝ) (t : ℝ) := 2*(2*u t+w t)*(x t^2+y t^2)

theorem secQ_same (u : ℝ → ℝ) : secQ u u = fun t => 3*u t^2 := by ext;unfold secQ;ring

theorem secondLoad_same (u x y : ℝ → ℝ) :
    secondLoad u u x y = fun t => 6*u t*(x t^2+y t^2) := by ext;unfold secondLoad;ring

theorem secondLoad_zero (u w x : ℝ → ℝ) :
    secondLoad u w x 0 = fun t => 2*(2*u t+w t)*x t^2 := by ext;simp [secondLoad]

theorem second_line (hp : Model (κ.problem R r β θ M η))
    (hr : Regime R r M η) (ht : Triple (κ.problem R r β θ M η) A F B)
    (D : Linearized (κ.problem R r β θ M η) A B) (ha : Profile A F u v)
    (hf : ContinuousOn f (Icc (-R) R))
    (h : ∀ Z : H (segment r R), read Z =ᵐ[dt (-R) R] f → 1 ≤ 2*r*⟪Z,B⟫_ℝ) :
    ∃ J j q, Line (0 : U (segment r R)) j q (fun t => 3*u t^2*j t+f t) ∧
      read (J : H (segment r R)) =ᵐ[dt (-R) R] j ∧
      1+2*r*β*⟪observe (segment r R) A,observe (segment r R) J⟫_ℝ ≤ κ.reward R η θ M j := by
  obtain ⟨Z,hZ⟩ := read_exists r (dt_memLp hf 2)
  obtain ⟨L,hl⟩ := D.inverse_exists hp (ht.1.1.bound hp le_rfl)
  let J := L (-Z)
  have he : Dirichlet J (D.Q J+Z) := by simpa only [sub_neg_eq_add,J] using hl (-Z)
  obtain ⟨j,q,hj,hq⟩ := read_dirichlet hr.geom he
  have hc := hj.cont (neg_le_self hr.outer.le)
  refine ⟨J,j,q,⟨⟨hj.congr ?_,hj.left,hj.right⟩,hr.geom,
    ((continuousOn_const.mul (ha.continuous.pow 2)).mul hc).add hf⟩,hq,
    Kernels.curvature_floor hp ht hr.layer hr.inside hc hq he (h Z hZ)⟩
  filter_upwards [read_add (D.Q J) Z,read_Q D J,hq,ha.value,hZ,applied_zero hr.geom] with
    t h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,h₂,h₃,h₄,h₅,h₆,Pi.zero_apply,sub_zero]

structure Trial (κ : Kernels) (β θ M η : ℝ) (A : H (segment r R))
    (u w : ℝ → ℝ) where
  G : U (segment r R)
  I : U (segment r R)
  ν : ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  J : H (segment r R)
  j : ℝ → ℝ
  h : ℝ → ℝ
  wave : Wave G I ν (secQ u w) x y p q
  norm : amount G^2+amount I^2 = 1
  line : Line (0 : U (segment r R)) j h (fun t => 3*u t^2*j t+secondLoad u w x y t)
  value : read J =ᵐ[dt (-R) R] j
  floor : 1+2*r*β*⟪observe (segment r R) A,observe (segment r R) J⟫_ℝ ≤ κ.reward R η θ M j

end HeatSelection.Cubic
