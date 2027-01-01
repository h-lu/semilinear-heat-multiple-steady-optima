module

public import HeatProof.ArcStrong

/-!
# Differentiation of bounded forms on strong pieces
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}


open Datum

theorem quadratic_ac (B : Form g) (h : Primitive s t X Y) (ht : s ≤ t) :
    AbsolutelyContinuousOnInterval (fun r => B (X r) (X r)) s t := by
  have ha := h.ac ht
  obtain ⟨R,hR⟩ := (isCompact_uIcc.image_of_continuousOn ha.continuousOn).exists_bound_of_continuousOn
    continuous_id.continuousOn
  have hb : 0 ≤ R := (norm_nonneg _).trans (hR _ (mem_image_of_mem X left_mem_uIcc))
  have hl : LipschitzOnWith ⟨2*‖B‖*R,by positivity⟩
      (fun x => B x x) (X '' uIcc s t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs,
      show B x x-B y y=B (x-y) x+B y (x-y) by rw [map_sub,sub_apply,map_sub];ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add (form_norm _ _ _) (form_norm _ _ _)).trans
    change _ ≤ 2*‖B‖*R*‖x-y‖
    have hi : ‖x‖ ≤ R := hR _ hx
    have hj : ‖y‖ ≤ R := hR _ hy
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hi hj)
      (mul_nonneg (norm_nonneg B) (norm_nonneg (x-y)))]
  exact hl.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) ha

theorem ac_le {u : ℝ → ℝ} (h : AbsolutelyContinuousOnInterval u s t) (ht : s ≤ t)
    (hl : ∀ᵐ r ∂dt s t, 0 ≤ deriv u r) : u s ≤ u t := by
  rw [← sub_nonneg,← h.integral_deriv_eq_sub,← dt_integral ht]
  exact integral_nonneg_of_ae hl

theorem ac_le_on {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) (hab : a ≤ b)
    (h : ∀ ⦃s t : ℝ⦄, a < s → s < t → t < b → u s ≤ u t) : u a ≤ u b := by
  rcases hab.eq_or_lt with rfl|ha
  · exact le_rfl
  obtain ⟨p,q,hp,hl,hr⟩ := inner_cuts ha
  exact le_of_tendsto_of_tendsto'
    (end_left hu hab (fun n => ⟨(hp n).1.le,((hp n).2.1.trans (hp n).2.2).le⟩) hl)
    (end_right hu hab (fun n => ⟨((hp n).1.trans (hp n).2.1).le,(hp n).2.2.le⟩) hr)
    (fun n => h (hp n).1 (hp n).2.1 (hp n).2.2)

end Spectral
end HeatSelection.Switch
