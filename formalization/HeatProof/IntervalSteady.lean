module

public import HeatProof.Regime

/-!
# Restrictions of the actual stationary solutions to the real axis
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

theorem axis_eq {f j : Point → ℝ} (h : f =ᵐ[dx (segment r R)] j) :
    read f =ᵐ[dt (-R) R] read j :=
  (axis_ae (r := r) (R := R) (P := fun ξ => f ξ = j ξ)).mp h

theorem read_sub (X Y : H (segment r R)) :
    read (X-Y : H (segment r R)) =ᵐ[dt (-R) R] fun t => read X t-read Y t :=
  axis_eq (Lp.coeFn_sub X Y)

theorem read_add (X Y : H (segment r R)) :
    read (X+Y : H (segment r R)) =ᵐ[dt (-R) R] fun t => read X t+read Y t :=
  axis_eq (Lp.coeFn_add X Y)

theorem read_scale (c : ℝ) (X : H (segment r R)) :
    read (c • X : H (segment r R)) =ᵐ[dt (-R) R] fun t => c*read X t :=
  axis_eq (Lp.coeFn_smul c X)

theorem read_Q (D : Linearized (κ.problem R r β θ M η) A B) (X : H (segment r R)) :
    read (D.Q X) =ᵐ[dt (-R) R] fun t => 3*read A t^2*read X t :=
  axis_eq (f := D.Q X) (j := fun ξ => 3*A ξ^2*X ξ) (q_value D X)

structure Profile (A : H (segment r R)) (F : U (segment r R)) (u v : ℝ → ℝ) : Prop
    extends Line F u v (fun t => u t^3) where
  value : read A =ᵐ[dt (-R) R] u

theorem steady_profile (hp : Model (κ.problem R r β θ M η))
    (ha : Steady (κ.problem R r β θ M η) A F) :
    ∃ u v, Profile A F u v := by
  obtain ⟨l,f,hl,hf,h⟩ := (steady_iff_drift hp.geometry).mp ha
  obtain ⟨u,v,hu,hv⟩ := read_dirichlet hp.geometry hl
  have h₁ : read f =ᵐ[dt (-R) R] fun t => read A t^3 :=
    axis_eq (r := r) (f := f) (j := fun ξ => A ξ^3) hf
  have h₂ := read_inject hp.geometry F
  rw [h] at h₂
  refine ⟨u,v,⟨⟨⟨hu.congr ?_,hu.left,hu.right⟩,hp.geometry,
    (hu.cont (neg_le_self hp.geometry.outer_pos.le)).pow 3⟩,hv⟩⟩
  filter_upwards [h₁,h₂,read_sub f l,hv] with t ht h' hf' hv'
  rw [hf',ht,hv'] at h'
  rw [← h',sub_sub_cancel]

theorem Profile.control (ha : Profile A F u v) : ControlBound R (amount F) u := by
  apply ha.bounded (amount_nonneg F)
  exact ha.gradient (fun t _ => by
    rw [← pow_succ']
    exact (show Even (3+1) by decide).pow_nonneg _)

theorem Profile.le (ha : Profile A F u v) (h : amount F ≤ C) :
    ControlBound R C u := ha.control.mono ha.positive (amount_nonneg F) h

end HeatSelection.Cubic
