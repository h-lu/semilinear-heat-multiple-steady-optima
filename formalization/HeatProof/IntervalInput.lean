module

public import HeatProof.InputMass

/-!
# Extension of interval inputs and the stationary scalar equation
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

def applied (F : U (segment r R)) := (Ioo (-r) r).indicator (read F)

theorem read_inject (hg : Allowed (segment r R)) (F : U (segment r R)) :
    read (inject hg F) =ᵐ[dt (-R) R] applied F := by
  have h := (axis_ae (r := r) (R := R) (P := fun ξ =>
    inject hg F ξ = (actuator (segment r R)).indicator (⇑F) ξ)).mp (inject_ae hg F)
  filter_upwards [h] with t ht
  have hiff : axis t ∈ actuator (segment r R) ↔ t ∈ Ioo (-r) r :=
    (axis_actuator t).trans abs_lt
  by_cases hx : t ∈ Ioo (-r) r
  · rw [indicator_of_mem (hiff.mpr hx)] at ht
    rw [applied,indicator_of_mem hx]
    exact ht
  rw [indicator_of_notMem (mt hiff.mp hx)] at ht
  rw [applied,indicator_of_notMem hx]
  exact ht

theorem applied_mem (hg : Allowed (segment r R)) (F : U (segment r R)) :
    MemLp (applied F) 2 (dt (-R) R) :=
  (read_mem (inject hg F)).ae_eq (read_inject hg F)

theorem applied_zero (hg : Allowed (segment r R)) :
    applied (0 : U (segment r R)) =ᵐ[dt (-R) R] 0 := by
  refine (read_inject hg _).symm.trans ?_
  rw [map_zero]
  exact (axis_ae (r := r) (R := R) (P := fun ξ => (0 : H (segment r R)) ξ = 0)).mp
    (Lp.coeFn_zero ℝ 2 (dx (segment r R)))

theorem input_restrict (h : r ≤ R) :
    (dt (-R) R).restrict (Ioo (-r) r) = dt (-r) r := by
  rw [dt,Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (neg_le_neg h) h)),
    Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rfl

theorem applied_int (h : r ≤ R) (F : U (segment r R)) :
    (∫ t, applied F t ∂dt (-R) R) = mass F := by
  rw [applied,integral_indicator measurableSet_Ioo,input_restrict h,mass]

theorem applied_L1 (hg : Allowed (segment r R)) (F : U (segment r R)) :
    (∫ t, |applied F t| ∂dt (-R) R) ≤ amount F := by
  have h : (fun t => |applied F t|) = (Ioo (-r) r).indicator (fun t => |read F t|) := by
    ext t
    simp only [applied,indicator]
    split <;> simp
  rw [h,integral_indicator measurableSet_Ioo,input_restrict (show r < R from hg.2.2.2).le]
  exact input_L1 hg.2.2.1 F

structure Line (F : U (segment r R)) (u v f : ℝ → ℝ) : Prop
    extends Ends R u v (fun t => f t-applied F t) where
  geom : Allowed (segment r R)
  regular : ContinuousOn f (Icc (-R) R)

theorem Line.positive (h : Line F u v f) : 0 < R :=
  lt_trans (show 0 < r from h.geom.2.2.1) h.geom.2.2.2

theorem Line.continuous (h : Line F u v f) : ContinuousOn u (Icc (-R) R) :=
  h.cont (neg_le_self h.positive.le)

theorem Line.derivative (h : Line F u v f) : ContinuousOn v (Icc (-R) R) :=
  h.slope (neg_le_self h.positive.le)

theorem Line.read_of (hg : Allowed (segment r R)) (hy : Dirichlet A Z)
    (hf : ContinuousOn f (Icc (-R) R))
    (he : read Z =ᵐ[dt (-R) R] fun t => f t-applied F t) :
    ∃ u v, Line F u v f ∧ read A =ᵐ[dt (-R) R] u := by
  obtain ⟨u,v,hu,ha⟩ := read_dirichlet hg hy
  exact ⟨u,v,⟨⟨hu.congr he,hu.left,hu.right⟩,hg,hf⟩,ha⟩

end HeatSelection.Cubic
