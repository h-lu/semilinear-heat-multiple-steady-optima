module

public import HeatProof.TargetPairing

/-!
# The exact scaled cost and its first variation in physical control coordinates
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

def amount (F : U (segment r R)) := Real.sqrt (2*r)*‖F‖

theorem amount_sq (hr : 0 < r) (F : U (segment r R)) : amount F^2 = 2*r*‖F‖^2 := by
  rw [amount,mul_pow,Real.sq_sqrt (by positivity)]

theorem amount_nonneg (F : U (segment r R)) : 0 ≤ amount F :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

theorem amount_pos (hr : 0 < r) (hF : F ≠ 0) : 0 < amount F :=
  mul_pos (Real.sqrt_pos.mpr (by positivity)) (norm_pos_iff.mpr hF)

def scaled (P : Problem (segment r R)) (X : H (segment r R)) (F : U (segment r R)) :=
  2*r*(running P X F - running P 0 0)

theorem Kernels.scaled_eq (hp : Model (κ.problem R r β θ M η))
    (hη : 0 < η) (hd : 2*η < R-r) (hu : ContinuousOn u (Icc (-R) R))
    (hx : read X =ᵐ[dt (-R) R] u) (F : U (segment r R)) :
    scaled (κ.problem R r β θ M η) X F =
      amount F^2/2 + r*β*‖observe (segment r R) X‖^2 - κ.reward R η θ M u := by
  have hr : 0 < r := hp.geometry.2.2.1
  have he := zero_pair hp hη hd hu hx
  rw [scaled,hp.running_change,sub_zero,sub_zero,inner_zero_left,amount_sq hr]
  change 2*r*(0+‖F‖^2/2+⟪sourceField hp 0,X⟫_ℝ+β/2*‖observe (segment r R) X‖^2) = _
  linarith only [he]

theorem source_delta (hp : Model P) (X Y : H (segment r R)) :
    ⟪sourceField hp X,Y⟫_ℝ = P.β*⟪observe (segment r R) X,observe (segment r R) Y⟫_ℝ +
      ⟪sourceField hp 0,Y⟫_ℝ := by
  simp only [sourceField,real_inner_smul_left,liftObs_inner,inner_sub_left,map_zero,inner_zero_left]
  ring

theorem Kernels.scaled_source (hp : Model (κ.problem R r β θ M η))
    (hη : 0 < η) (hd : 2*η < R-r) (hu : ContinuousOn u (Icc (-R) R))
    (hx : read X =ᵐ[dt (-R) R] u) (A : H (segment r R)) :
    2*r*⟪sourceField hp A,X⟫_ℝ =
      2*r*β*⟪observe (segment r R) A,observe (segment r R) X⟫_ℝ - κ.reward R η θ M u := by
  rw [source_delta,mul_add,zero_pair hp hη hd hu hx]
  change 2*r*(β*_) + _ = _
  ring

theorem adjoint_graph (hp : Model (κ.problem R r β θ M η))
    (ht : Triple (κ.problem R r β θ M η) A F B)
    (D : Linearized (κ.problem R r β θ M η) A B) :
    Dirichlet B (D.Q B-sourceField hp A) := by
  obtain ⟨l,hl,he⟩ := ht.2.1
  have hb : Dirichlet B (D.Q B-sourceField hp A) := by
    have h : D.Q B-sourceField hp A = l := by
      apply Lp.ext
      filter_upwards [he,Lp.coeFn_sub (D.Q B) (sourceField hp A),D.potential B,
        sourceField_ae hp A] with ξ h₁ h₂ h₃ h₄
      rw [h₂,Pi.sub_apply,h₃,h₄]
      linarith only [h₁]
    rwa [h]
  exact hb

theorem Kernels.minimal (hp : Model (κ.problem R r β θ M η))
    (ht : Triple (κ.problem R r β θ M η) A F B)
    (hη : 0 < η) (hd : 2*η < R-r) (hu : ContinuousOn u (Icc (-R) R))
    (hx : read X =ᵐ[dt (-R) R] u) (hw : Dirichlet X (D.Q X-inject hp.geometry G)) :
    2*r*⟪F,G⟫_ℝ + 2*r*β*⟪observe (segment r R) A,observe (segment r R) X⟫_ℝ =
      κ.reward R η θ M u := by
  have hb := adjoint_graph hp ht D
  have h := D.green hw hb
  rw [inject_inner,← neg_eq_iff_eq_neg.mpr (ht.feedback hp),inner_neg_right,
    real_inner_comm (sourceField hp A),real_inner_comm F] at h
  linarith only [scaled_source hp hη hd hu hx A,congrArg (fun x => 2*r*x) h]

end HeatSelection.Cubic
