module

public import HeatProof.ModeBasis

/-!
# Linearized position speed as the observation through a turn
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}


def velocity (i : Bool) : Dial := position.comp (h.matrix i)

theorem velocity_eq (i : Bool) (x : Spectral.Phase) : h.velocity i x = (h.matrix i x).1 := rfl

theorem second_row (i : Bool) (x : Spectral.Phase) :
    h.velocity i (h.matrix i x) = (w.rate i)^2*x.1 := by
  obtain ⟨hm,ha,hb⟩ := h.modes i
  let p := (h.velocity i).comp (h.matrix i)-(w.rate i)^2 • position
  have he {s : ℝ} (y : Spectral.Phase) (hs : h.matrix i y = s • y) (hr : s^2 = (w.rate i)^2) :
      p y = 0 := by
    unfold p velocity
    rw [sub_apply,smul_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hs,map_smul,hs,map_smul,
      map_smul,← hr]
    simp only [smul_eq_mul]
    ring
  exact sub_eq_zero.mp (spanning p (he _ ha (neg_sq _)) (he _ hb rfl) hm x)

theorem velocity_split (i : Bool) (x : Spectral.Phase) :
    h.velocity i x = h.velocity i horizontal*x.1+h.velocity i vertical*x.2 := by
  conv => lhs;rw [phase_expand x]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem Flat.dial_positive {h : Patch m w d a δ} {η : ℝ} (u : h.Flat η) (i : Bool) :
    1/2 ≤ h.velocity i Params.vertical := by
  have hd := ((h.matrix i-nilpotent).le_opNorm Params.vertical).trans
    (mul_le_mul_of_nonneg_right (u.jacobian_close _) (norm_nonneg _))
  rw [vertical_norm,mul_one] at hd
  have hh := (norm_fst_le _).trans hd
  rw [sub_apply,Prod.fst_sub,phase_nil,Real.norm_eq_abs] at hh
  change |h.velocity i Params.vertical-1| ≤ η at hh
  linarith only [abs_le.mp hh,u.small]

end Datum.Bounds.Patch
end HeatSelection.Switch
