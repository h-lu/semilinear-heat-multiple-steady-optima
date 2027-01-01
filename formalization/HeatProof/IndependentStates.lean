module

public import HeatProof.TrackedShot

/-!
# The two reference coordinates can be recovered from the state component alone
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


theorem conj_state_ne (D : Datum g) : D.conjugate.1 ≠ 0 := by
  intro he
  have hh := first_eq D.conjugate_graph
  rw [he,map_zero,zero_add] at hh
  have hu : D.Y = inside D.hg D.conjugate.2 :=
    sub_eq_zero.mp (hh.unique (Dirichlet.zero _))
  apply D.not_zero
  filter_upwards [D.Y_pos,inside_ae D.hg D.conjugate.2] with ξ hp hi
  by_cases hx : ξ ∈ actuator g
  · exact off_control D.test hx
  rw [hu,hi,indicator_of_notMem hx,zero_mul] at hp
  exact (lt_irrefl _ hp).elim

def spread (D : Datum g) := min ‖D.Y‖ ‖D.conjugate.1‖

theorem spread_pos (D : Datum g) : 0 < D.spread :=
  lt_min (norm_pos_iff.mpr D.Y_ne) (norm_pos_iff.mpr D.conj_state_ne)

theorem plane_state (D : Datum g) (x : Spectral.Phase) :
    D.spread * ‖x‖ ≤ ‖(embed D x).1‖ := by
  have ho : ⟪D.Y,D.conjugate.1⟫_ℝ = 0 := by
    have he := D.read_conjugate
    rw [read_formula,div_eq_zero_iff] at he
    rw [real_inner_comm]
    exact he.resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr D.Y_ne))
  have hh : ‖(embed D x).1‖^2 =
      (‖D.Y‖ * |x.1|)^2 + (‖D.conjugate.1‖ * |x.2|)^2 := by
    change ‖x.1 • D.Y+x.2 • D.conjugate.1‖^2 = _
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs]
    ring
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,mul_max_of_nonneg _ _ D.spread_pos.le]
  apply max_le
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hh]
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [hh]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem read_embed (D : Datum g) (x : Spectral.Phase) :
    D.read (embed D x) = x.1 := by
  simp [embed_eq,plane,D.read_conjugate,D.read_axis]

end Datum
end HeatSelection.Switch
