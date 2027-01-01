module

public import HeatProof.GroundOrder

/-!
# Vanishing of the least possible negative multiple of the principal state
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
variable (D : Datum g) {x y : H g} {s r t c a b : ℝ} {X : ℝ → E g} {R : Path g}


theorem improve_floor (hc : 0 < c) : ∃ b, 0 ≤ b ∧ b < c ∧
    ∀ x, -c • D.Y ≤ x → -b • (D.threshold • D.mulN D.Y) ≤ D.feedback x := by
  obtain ⟨a,ha,hh⟩ := D.on_bump
  have hr : 1 < root (c*a) := sub_pos.mp (shape_pos (mul_pos hc ha).ne')
  refine ⟨c / root (c*a),div_nonneg hc.le (root_pos _).le,div_lt_self hc hr,
    fun x hx => D.feedback_floor _ ?_⟩
  filter_upwards [hh,(Lp.coeFn_le _ _).mpr hx,Lp.coeFn_smul (-c) D.Y] with ξ hξ he hq hn
  apply le_trans _ (slope_mono he)
  rw [hq,Pi.smul_apply,smul_eq_mul,slope,neg_mul,neg_mul,neg_div,neg_le_neg_iff,
    div_mul_eq_mul_div]
  have ht := ha.trans_le (hξ hn)
  refine div_le_div_of_nonneg_left (mul_pos hc ht).le (root_pos _) ?_
  unfold root
  rw [neg_sq]
  exact Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ (mul_pos hc ha).le
    (mul_le_mul_of_nonneg_left (hξ hn) hc.le) _))

variable {D}

theorem slide {S : Set ℝ} {Y : Path g}
    (h : ∀ c : ℝ, 0 ≤ c → (∀ r ∈ S, -c • (D.threshold • D.mulN D.Y) ≤ D.feedback (Y r)) →
      ∀ r ∈ S, -c • D.Y ≤ Y r) : ∀ r ∈ S, 0 ≤ Y r := by
  let A := {c : ℝ | 0 ≤ c ∧ ∀ r ∈ S, -c • D.Y ≤ Y r}
  have hc : IsClosed A := by
    simp only [A,ofPred_and,ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun r =>
      isClosed_iInter fun _ => isClosed_le
        (continuous_id.neg.smul continuous_const) continuous_const)
  have hn : A.Nonempty := by
    obtain ⟨c,hc,he⟩ := D.initial_floor
    exact ⟨c,hc.le,h c hc.le (fun r _ => he _)⟩
  have hb : BddBelow A := ⟨0,fun _ ha => ha.1⟩
  have hm : sInf A ∈ A := hc.csInf_mem hn hb
  rcases hm.1.eq_or_lt with he|hp
  · have ht := hm.2
    rw [← he,neg_zero,zero_smul] at ht
    exact ht
  obtain ⟨b,hb',hl,hh⟩ := D.improve_floor hp
  exact ((csInf_le hb (show b ∈ A from ⟨hb',h b hb' fun r hr => hh _ (hm.2 r hr)⟩)).not_gt hl).elim

end Datum
end HeatSelection.Switch
