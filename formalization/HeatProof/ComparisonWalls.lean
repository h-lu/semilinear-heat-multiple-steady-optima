module

public import HeatProof.InteriorLocalization

/-!
# Boundary control of the generalized zero mode and reference resolvent
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}


def Capped (x : H g) := ∃ M : ℝ, 0 < M ∧ BoundedBy x M
def ByWall (x : H g) := ∃ M : ℝ, 0 < M ∧ WallBound x M

theorem cap_of_bound (h : BoundedBy x c) : Capped x :=
  ⟨max 1 c,lt_max_of_lt_left one_pos,h.mono (le_max_right _ _)⟩

theorem Capped.smul (h : Capped x) (r : ℝ) : Capped (r • x) :=
  cap_of_bound (scale_bounded h.choose_spec.2 r)

theorem Capped.neg (h : Capped x) : Capped (-x) := by simpa using h.smul (-1)

theorem Capped.sub (h : Capped x) (e : Capped y) : Capped (x-y) :=
  cap_of_bound (h.choose_spec.2.sub e.choose_spec.2)

theorem Capped.add (h : Capped x) (e : Capped y) : Capped (x+y) := by
  simpa only [sub_neg_eq_add] using h.sub e.neg

theorem Capped.mulN (D : Datum g) (h : Capped x) : Capped (D.mulN x) := by
  obtain ⟨M,hM,hm⟩ := h
  obtain ⟨N,hN,hn⟩ := D.weight_bound
  refine ⟨N*M,mul_pos hN hM,?_⟩
  filter_upwards [hn,hm,D.mulN_ae x] with ξ ha hb he
  rw [he,abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) hN.le

theorem Capped.inside (hg : Allowed g) (h : Capped x) : Capped (inside hg x) := by
  obtain ⟨M,hM,hm⟩ := h
  refine ⟨M,hM,?_⟩
  filter_upwards [hm,inside_ae hg x] with ξ ha he
  rw [he]
  by_cases h : ξ ∈ actuator g
  · rwa [indicator_of_mem h,one_mul]
  rw [indicator_of_notMem h,zero_mul,abs_zero]
  exact hM.le

theorem Capped.wall (hg : Allowed g) (h : Capped y) (hx : Dirichlet x (x-y)) : ByWall x :=
  ⟨_,h.choose_spec.1,wall_bound hg hx h.choose_spec.1.le h.choose_spec.2⟩

theorem ref_cap (h : Graph D.ref Z F) : Capped Z.1 ∧ Capped Z.2 :=
  ⟨cap_of_bound (h.1.bounded D.hg),cap_of_bound (h.2.bounded D.hg)⟩

theorem ref_wall (h : Graph D.ref Z F) (h₁ : Capped F.1) (h₂ : Capped F.2) :
    ByWall Z.1 ∧ ByWall Z.2 := by
  obtain ⟨hy,hr⟩ := ref_cap h
  constructor
  · apply ((hr.inside D.hg).sub h₁).wall D.hg
    convert first_eq h using 1
    rw [ContinuousLinearMap.id_apply]
    abel
  apply (((hy.mulN D).smul D.threshold).add h₂).wall D.hg
  convert second_eq h using 1
  rw [neg_apply,smul_apply,ContinuousLinearMap.id_apply]
  abel

theorem conj_wall (D : Datum g) : ByWall D.conjugate.1 ∧ ByWall D.conjugate.2 :=
  ref_wall D.conjugate_graph (ref_cap D.axis_graph).1 (ref_cap D.axis_graph).2

theorem mode_wall (hg : Allowed g) (p : Mode g) : ByWall p.φ :=
  ((cap_of_bound (p.graph.bounded hg)).smul p.rate).wall hg p.graph

end Datum
end HeatSelection.Switch
