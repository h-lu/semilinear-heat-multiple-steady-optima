module

public import HeatProof.SlowTest

/-!
# Converting spatial boundary estimates to order inequalities in L²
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

variable {S I : Set ℝ} {Y R f j u v : Path g} {p : Mode g}


def AboveWall (x : H g) : Prop := ∃ a : ℝ, 0 < a ∧ Picone.Floor x a

theorem AboveWall.nonneg (hg : Allowed g) (h : AboveWall x) : 0 ≤ x :=
  (Lp.coeFn_nonneg _).mp ((Picone.Floor.strict h.choose_spec.2 hg h.choose_spec.1).mono
    fun _ hh => hh.le)

theorem scale_nonneg (ha : 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ a • x := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [Lp.coeFn_smul a x,(Lp.coeFn_nonneg _).mpr hx] with ξ he hh
  rw [he,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  exact mul_nonneg ha hh

theorem scale_mono (hx : 0 ≤ x) (ha : a ≤ b) : a • x ≤ b • x :=
  sub_nonneg.mp (by rw [← sub_smul];exact scale_nonneg (sub_nonneg.mpr ha) hx)

theorem ordered_smul (ha : 0 ≤ a) (hx : x ≤ y) : a • x ≤ a • y :=
  sub_nonneg.mp (by rw [← smul_sub];exact scale_nonneg ha (sub_nonneg.mpr hx))

theorem AboveWall.smul (h : AboveWall x) (hc : 0 < c) : AboveWall (c • x) := by
  obtain ⟨a,ha,hh⟩ := h
  refine ⟨_,mul_pos hc ha,?_⟩
  filter_upwards [hh,Lp.coeFn_smul c x] with ξ h₁ h₂
  rw [h₂,Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ hc.le

theorem AboveWall.covers (h : AboveWall x) (hy : ByWall y) : ∃ c : ℝ, 0 < c ∧ c • y ≤ x := by
  obtain ⟨a,ha,hh⟩ := h
  obtain ⟨b,hb,he⟩ := hy
  refine ⟨_,div_pos ha hb,(Lp.coeFn_le _ _).mp ?_⟩
  filter_upwards [hh,he,Lp.coeFn_smul (a/b) y] with ξ h₁ h₂ h₃
  rw [h₃,Pi.smul_apply,smul_eq_mul]
  apply le_trans _ h₁
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₂) (div_pos ha hb).le).trans
  rw [← mul_assoc,div_mul_cancel₀ _ hb.ne']

theorem AboveWall.dominates (h : AboveWall x) (hy : ByWall y) : ∃ c : ℝ, 0 < c ∧ y ≤ c • x := by
  obtain ⟨a,ha,hh⟩ := h.covers hy
  have he := ordered_smul (inv_pos.mpr ha).le hh
  rw [inv_smul_smul₀ ha.ne'] at he
  exact ⟨_,inv_pos.mpr ha,he⟩

theorem Between.above (h : Between x c d) (hc : 0 < c) : AboveWall x :=
  ⟨_,hc,h.mono fun _ he => he.1⟩

theorem Between.by_wall (h : Between x c d) (hg : Allowed g) (hc : 0 < c) (hd : 0 < d) :
    ByWall x := by
  refine ⟨d,hd,?_⟩
  filter_upwards [h,(Lp.coeFn_nonneg _).mpr ((h.above hc).nonneg hg)] with ξ hi hx
  rw [abs_of_nonneg hx]
  exact hi.2

theorem mode_floor (p : Mode g) : AboveWall p.φ := ⟨p.c,p.ground.pos,p.ground.floor⟩

theorem state_wall (D : Datum g) : ByWall D.Y :=
  ⟨D.ceiling,D.ceiling_pos,D.upper_Y⟩

theorem state_pos (D : Datum g) : 0 ≤ D.Y := AboveWall.nonneg D.hg D.lower_Y
theorem price_pos (D : Datum g) : 0 ≤ D.P := AboveWall.nonneg D.hg D.lower_P

end Datum
end HeatSelection.Switch
