module

public import HeatProof.PotentialSolve

/-!
# Uniform bounds from the quadratic Dirichlet barrier
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {p q w : Path g} {R K A : ℝ}

theorem BoundedBy.norm_le (hx : BoundedBy x R) : ‖x‖ ≤ R * ‖ones g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hx,ones_ae (g := g)] with ξ h h'
  simpa only [h',norm_one,mul_one,Real.norm_eq_abs] using h

theorem wall_cap (hg : Allowed g) (ha : 0 ≤ A) :
    ∃ B L : H g, Dirichlet B L ∧
      ∀ᵐ ξ ∂dx g, 0 ≤ B ξ ∧ B ξ ≤ A*g.R^2 ∧ L ξ ≤ -A := by
  have hw : Dirichlet (field (wall g) (wall_smooth g).continuous)
      (field (lap (wall g)) (lap_smooth (wall_smooth g)).continuous) := by
    simpa only [mul_one] using wall_dirichlet hg
      (φ := (1 : Space g → ℝ)) contDiff_const
  refine ⟨_,_,hw.smul A,?_⟩
  filter_upwards [Lp.coeFn_smul A (field (wall g) (wall_smooth g).continuous),
    Lp.coeFn_smul A (field (lap (wall g)) (lap_smooth (wall_smooth g)).continuous),
    field_ae (hf := (wall_smooth g).continuous),
    field_ae (hf := (lap_smooth (wall_smooth g)).continuous), dx_ae g] with ξ h₁ h₂ h₃ h₄ hξ
  simp only [h₁,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄]
  refine ⟨mul_nonneg ha ((wall_pos hg).mpr hξ).le,
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) ha,?_⟩
  have hl : lap (wall g) ξ = (g.n:ℝ) * (-2) := by
    simp only [lap,Finset.sum_apply,partial_wall,partial_smul (coord_smooth _),
      partial_coord,↓reduceIte,Pi.smul_apply,smul_eq_mul,mul_one,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hl]
  have hn : (1:ℝ) ≤ g.n := by exact_mod_cast hg.1
  linarith only [ha,mul_le_mul_of_nonneg_left hn ha]

theorem Dirichlet.frozen {B L : H g} (hd : Dirichlet B L) (s T : ℝ) :
    Derivatives s T (fun _ => B) 0 (fun _ => L) :=
  ⟨MemLp.zero,memLp_const _,by simp,Eventually.of_forall fun _ => hd⟩

theorem Derivatives.upper_wall (hd : Derivatives 0 T p v h)
    (hg : Allowed g) (ha : 0 ≤ A) (h₀ : p 0 = 0)
    (he : ∀ᵐ r ∂dt 0 T, ∀ᵐ ξ ∂dx g, 0 < p r ξ → v r ξ ≤ h r ξ + A)
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ ξ ∂dx g, p t ξ ≤ A*g.R^2 := by
  obtain ⟨B,L,hB,hL⟩ := wall_cap hg ha
  have hd' := (hd.restrict le_rfl ht.2).sub (hB.frozen 0 t)
  have h₁ := hd'.upper ht.1 hg (le_refl 0) (by
    filter_upwards [ae_mono (dt_mono le_rfl ht.2) he] with r hr
    filter_upwards [hr,hL,Lp.coeFn_sub (p r) B,Lp.coeFn_sub (h r) L] with ξ h₁ h₂ h₃ h₄
    simp only [Pi.sub_apply,Pi.zero_apply,sub_zero,h₃,h₄]
    intro hpos
    linarith only [h₁ (lt_of_le_of_lt h₂.1 (sub_pos.mp hpos)),h₂.2.2])
  simp only [Pi.sub_apply,h₀,zero_sub] at h₁
  rw [(Barrier.energy_zero hg le_rfl _).mpr (show ∀ᵐ ξ ∂dx g, (-B) ξ ≤ 0 by
    filter_upwards [hL,Lp.coeFn_neg B] with ξ hb hn
    simp only [hn,Pi.neg_apply,neg_nonpos,hb.1])] at h₁
  have hh := (Barrier.energy_zero hg le_rfl _).mp
    (h₁.antisymm (Barrier.energy_nonneg hg le_rfl _))
  filter_upwards [hh,hL,Lp.coeFn_sub (p t) B] with ξ hξ hl hb
  rw [hb,Pi.sub_apply] at hξ
  exact (sub_nonpos.mp hξ).trans hl.2.1

end HeatSelection
