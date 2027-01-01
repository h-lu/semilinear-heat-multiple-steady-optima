module

public import HeatProof.ExteriorLimit

/-!
# Inward coordinates on the two half intervals
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic


inductive Side
  | left | right

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {n m : ℕ} {ψ φ : ℝ → ℝ}
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}
variable {A B Z H₁ H₂ J : H (segment r R)} {F G I : U (segment r R)}
    {P : Problem (segment r R)} {hp : Model P}
    {D : Linearized (κ.problem R r β θ M η) A B}
variable {x Q : ℝ → ℝ}
variable {ρ e σ' τ : ℕ → ℝ} {σ ι : ℕ → ℕ} {U₁ U₂ V₁ V₂ : ℕ → ℝ → ℝ}
variable {i : Side} {d₁ d₂ : Side → ℝ → ℝ} {g₁ g₂ : ℕ → ℝ → ℝ}

def Side.atX (i : Side) (R t : ℝ) := match i with
  | .left => t-R
  | .right => R-t

def face (i : Side) (R : ℝ) (u : ℝ → ℝ) (t : ℝ) := u (i.atX R t)
def inward (i : Side) (R : ℝ) (v : ℝ → ℝ) (t : ℝ) := match i with
  | .left => v (t-R)
  | .right => -v (R-t)

@[simp] theorem face_end (i : Side) (R : ℝ) (u : ℝ → ℝ) :
    face i R u R = u 0 := by cases i <;> simp [face,Side.atX]

@[simp] theorem Line.face_start (he : Line F u v f) (i : Side) :
    face i R u 0 = 0 := by cases i <;> simp [face,Side.atX,he.left,he.right]

theorem Side.mem (i : Side) (ht : t ∈ Icc 0 R) : i.atX R t ∈ Icc (-R) R := by
  obtain ⟨ht,ht'⟩ := ht
  cases i <;> simp only [atX,mem_Icc] <;> constructor <;> linarith

theorem face_cont (i : Side) (hu : ContinuousOn u (Icc (-R) R)) :
    ContinuousOn (face i R u) (Icc 0 R) :=
  hu.comp (f := i.atX R) (by cases i <;> unfold Side.atX <;> fun_prop) (fun _ ht => i.mem ht)

theorem FieldLimit.face_limit (hu : FieldLimit (-R) R U₁ u) (i : Side) :
    FieldLimit 0 R (fun n => face i R (U₁ n)) (face i R u) := by
  obtain ⟨C,hC,h⟩ := hu.bound
  exact ⟨fun n => face_cont i (hu.regular n),face_cont i hu.cont,
    ⟨C,hC,fun n _ ht => h n _ (i.mem ht)⟩,fun _ ht => hu.atPoint _ (i.mem ht)⟩

theorem scalar_reverse (hy : Primitive (R-b) (R-a) u v) :
    Primitive a b (backwards R u) (-(backwards R v)) := by
  have hm := backwards_dt R a b
  refine ⟨(hm.integrable_comp_of_integrable hy.1).neg,fun t ht => ?_⟩
  have he := hy.2 (R-t) ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
  have h := hy.2 _ (right_mem_Icc.mpr (sub_le_sub_left (ht.1.trans ht.2) R))
  have hk := dt_integral_add (sub_le_sub_left ht.2 R) (sub_le_sub_left ht.1 R) hy.1
  simp only [backwards,Pi.neg_apply,integral_neg,
    (backwards_dt R a t).integral_comp (MeasurableEquiv.subLeft R).measurableEmbedding v]
  rw [h,he,← hk]
  abel

theorem face_split (hR : 0 ≤ R) (hu : ContinuousOn u (Icc (-R) R)) :
    (∫ t, face .left R u t ∂dt 0 R)+(∫ t, face .right R u t ∂dt 0 R) =
      ∫ t, u t ∂dt (-R) R := by
  have hl : face .left R u = fun t => u (-R+t) := by
    ext t
    rw [face,Side.atX,sub_eq_neg_add]
  have hr : face .right R u = fun t => u (R-t) := rfl
  rw [hl,hr,offset_integral,(backwards_dt R 0 R).integral_comp
    (MeasurableEquiv.subLeft R).measurableEmbedding u,add_zero,neg_add_cancel,sub_self,sub_zero]
  exact dt_integral_add (neg_nonpos.mpr hR) hR (dt_cont_int hu)

end HeatSelection.Cubic
