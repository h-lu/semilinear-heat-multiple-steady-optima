module

public import HeatProof.LineShape

/-!
# Directional derivative of the shifted potential and its Taylor error
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral Local
namespace Datum.Params
variable {D : Datum g} (p : Params D) {a δ : ℝ} {d : Decay D} {X Y : E g}


theorem differentiate (X Y : E g) {M : ℝ} (hy : BoundedBy Y.1 M) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p.potential (X+s • Y)) (symp (p.force (X+t • Y)) Y) t := by
  have hs := shape_line (u := X.1) hy t
  have hh := HasDerivAt.inner ℝ (hasDerivAt_const t (bump D.test)) hs
  have hr := HasDerivAt.inner ℝ (line_deriv X.2 Y.2 t) hs
  have ho := form_line (T := outside g) ⟨_,outside_ae g⟩ X.1 Y.1 t
  have hn := form_line (T := D.mulN) ⟨_,D.mulN_ae⟩ X.1 Y.1 t
  have he := (((hh.const_mul p.l).sub (hr.const_mul p.ε)).sub
    (ho.const_mul (p.β/2))).sub (hn.const_mul (D.threshold/2))
  convert he using 1 <;> try rfl
  simp only [force,load,symp,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    inner_neg_left,inner_sub_left,real_inner_smul_left,inner_zero_left]
  rw [← (multSlope_ae _).symm,← (multSlope_ae _).symm,bump_slope,real_inner_comm (Shape _) Y.2]
  ring

variable {p}

theorem Valid.potential_error (h : p.Valid d a δ) (hx : PairBound X a) (hy : PairBound Y a) :
    |p.potential Y-p.potential X-symp (p.force X) (Y-X)| ≤ 2*p.L a*‖Y-X‖^2 := by
  let Z := Y-X
  let c := symp (p.force X) Z
  have hd (t : ℝ) := (p.differentiate X Z (hy.1.sub hx.1) t).sub ((hasDerivAt_id' t).mul_const c)
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) (C := 2*p.L a*‖Y-X‖^2) (by
      intro t ht
      rw [one_mul,Real.norm_eq_abs]
      unfold c
      rw [← sub_symp]
      apply (symp_norm _ _).trans
      rw [← h.agree hx,← h.agree (bounded_segment hx hy (Ico_subset_Icc_self ht))]
      have hh := h.sheet.lip (X+t • Z) X
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at hh
      have hi := hh.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
        (norm_nonneg Z) ht.2.le) h.sheet.nonneg)
      rw [sq,mul_assoc 2,mul_assoc 2,← mul_assoc (p.L a)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (norm_nonneg Z)) two_pos.le)
  simpa only [Pi.sub_apply,one_smul,zero_smul,zero_mul,one_mul,add_zero,sub_zero,c,Z,
    add_sub_cancel,sub_right_comm (p.potential Y),Real.norm_eq_abs] using he

end Datum.Params
end HeatSelection.Switch
