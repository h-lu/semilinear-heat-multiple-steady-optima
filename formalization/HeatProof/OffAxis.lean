module

public import HeatProof.GapTransfer

/-!
# Splitting a graph state along the normalized optimal state
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Well
variable {D : Datum g} (w : D.Well)


theorem A_ne : w.A ≠ 0 := fun h => w.a_ne (by rw [← w.unscale_a,h,smul_zero])

def coord (x : H g) : ℝ := ⟪x,w.A⟫_ℝ / ‖w.A‖^2
def off (x : H g) : H g := x - w.coord x • w.A

theorem orthogonal (x : H g) : ⟪w.off x,w.A⟫_ℝ = 0 := by
  rw [off,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,coord,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr w.A_ne)),sub_self]

theorem split (x : H g) : w.off x + w.coord x • w.A = x := sub_add_cancel _ _
theorem reverse_split (x : H g) : w.coord x • w.A + w.off x = x := add_sub_cancel _ _

theorem axis_off (z : ℝ) : w.off (z • w.A) = 0 := by
  rw [off,coord,real_inner_smul_left,real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr w.A_ne)),sub_self]

end Datum.Well

namespace Datum.Bounds.Fits
variable {D : Datum g} {b : Bounds D} {w : D.Well} {h : b.Fits w} {x y : H g}

theorem normalized (h : b.Fits w) : Dirichlet w.A (w.A-h.W w.A) := by
  have ht := h.state.smul w.d⁻¹
  rw [smul_sub,← map_smul] at ht
  exact ht

theorem Stable.off (hs : h.Stable) (hd : Dirichlet x y) :
    b.gap/2 * ‖w.off x‖^2 ≤ ⟪x,x-y⟫_ℝ - ⟪x,h.W x⟫_ℝ := by
  let z := w.coord x
  have hh := hd.sub (h.normalized.smul z)
  have ht := hs _ _ hh (w.orthogonal x)
  have he : (x-z • w.A)-(y-z • (w.A-h.W w.A))-h.W (x-z • w.A) = x-y-h.W x := by
    rw [map_sub,map_smul,smul_sub]
    abel
  have hz := hd.symm_inner h.normalized
  rw [inner_sub_right,← h.diagW.symm] at hz
  have ho : ⟪w.A,x-y-h.W x⟫_ℝ = 0 := by
    rw [inner_sub_right,inner_sub_right,real_inner_comm x w.A,real_inner_comm y w.A,
      real_inner_comm (h.W x) w.A]
    linarith only [hz]
  rw [← inner_sub_right,he,inner_sub_left,real_inner_smul_left,ho,mul_zero,
    sub_zero,inner_sub_right] at ht
  exact ht

def lateral (b : Bounds D) := b.bottom*b.gap
theorem lateral_pos (b : Bounds D) : 0 < lateral b := mul_pos b.low_pos b.gap_pos

theorem Stable.lower (hs : h.Stable) (hd : Dirichlet x y) :
    lateral b * ‖w.off x‖^2 ≤
      2*⟪h.Q x,x-y⟫_ℝ - (⟪x,h.M x⟫_ℝ + ⟪h.Q x,h.W x⟫_ℝ) := by
  have hh := Picone.lower D.hg b.pos (fits_pair h).floor (fits_pair h).lower
    h.diagW h.diagM h.diagQ h.state_unit h.adjoint_unit hd
  unfold lateral
  linarith only [hh,mul_le_mul_of_nonneg_left (hs.off hd) b.low_pos.le]

end Datum.Bounds.Fits
end HeatSelection.Switch
