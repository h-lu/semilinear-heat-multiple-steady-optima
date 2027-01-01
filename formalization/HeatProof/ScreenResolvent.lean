module

public import HeatProof.WellRange

/-!
# Positive symmetric resolvents for the spatial inequality
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Picone
variable {f h x y A P : H g} {t : ℝ} {hg : Allowed g} {ht : 0 < t}


def J (hg : Allowed g) (ht : 0 < t) := resolve (pure_model hg) ht

theorem link : Drift (pureHeat g) x f ↔ Dirichlet x (-f) := by
  constructor
  · intro hd
    obtain ⟨z,hz,he⟩ := Drift.iff_pointwise.mp hd
    have eq : -f = z := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_neg f,he] with ξ h₁ h₂
      simp only [h₁,h₂,Pi.neg_apply,pureHeat,add_zero,neg_neg]
    rwa [eq]
  · intro hd
    exact ⟨-f,0,hd,(Lp.coeFn_zero ℝ 2 (dx g)).mono (fun _ e => e),by simp⟩

theorem J_graph (hg : Allowed g) (ht : 0 < t) (x : H g) :
    Dirichlet (J hg ht x) (t⁻¹ • (J hg ht x-x)) := by
  have h := link.mp (resolve_graph (pure_model hg) ht x)
  rw [yosida,← smul_neg,neg_sub] at h
  exact h

theorem J_iff : J hg ht x = y ↔ Dirichlet y (t⁻¹ • (y-x)) := by
  constructor
  · rintro rfl
    exact J_graph hg ht _
  intro hy
  have h : Drift (pureHeat g) y (t⁻¹ • (x-y)) :=
    link.mpr (by rw [← smul_neg,neg_sub];exact hy)
  simpa only [J,smul_inv_smul₀ ht.ne',add_sub_cancel] using resolve_eq (pure_model hg) ht h

theorem J_sub (hg : Allowed g) (ht : 0 < t) (x y : H g) :
    J hg ht (x-y) = J hg ht x-J hg ht y := by
  rw [J_iff,sub_sub_sub_comm,smul_sub]
  exact (J_graph hg ht x).sub (J_graph hg ht y)

theorem J_smul (hg : Allowed g) (ht : 0 < t) (c : ℝ) (x : H g) :
    J hg ht (c • x) = c • J hg ht x := by
  rw [J_iff,← smul_sub,smul_comm]
  exact (J_graph hg ht x).smul c

theorem J_symm (hg : Allowed g) (ht : 0 < t) (x y : H g) :
    ⟪J hg ht x,y⟫_ℝ = ⟪x,J hg ht y⟫_ℝ := by
  have h := (J_graph hg ht x).symm_inner (J_graph hg ht y)
  rw [real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right] at h
  exact sub_right_inj.mp (mul_left_cancel₀ (inv_pos.mpr ht).ne' h)

theorem J_pos (hg : Allowed g) (ht : 0 < t) (hx : Positive x) : Positive (J hg ht x) := by
  apply elliptic_nonneg hg (J_graph hg ht x) (inv_pos.mpr ht)
  filter_upwards [hx,Lp.coeFn_smul t⁻¹ (J hg ht x - x),Lp.coeFn_sub (J hg ht x) x]
    with ξ ha hb hc
  rw [hb,Pi.smul_apply,smul_eq_mul,hc,Pi.sub_apply]
  exact fun _ => mul_le_mul_of_nonneg_left (sub_le_self _ ha) (inv_pos.mpr ht).le

end Picone
end HeatSelection.Switch
