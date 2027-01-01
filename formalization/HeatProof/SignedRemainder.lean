module

public import HeatProof.ExitOrientation

/-!
# One-sided control of the shifted adjoint, including the terminal layer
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
namespace Datum.Well
variable {D : Datum g} (w : D.Well) {T R s t : ℝ} {x : H g} {y p : Path g} {u : Input g}

open Bounds
variable {K M A B : ℝ} {X : ℝ → E g}
namespace Shot
variable {w} (h : w.Shot K T X)
include h


theorem signed (hw : w.Slim) (ht : t ∈ Icc 0 T) :
    ∀ᵐ ξ ∂dx g, -w.ε*(7*(K+ceilingN D)) ≤ w.ε*(X t).2 ξ ∧
      w.ε*(X t).2 ξ ≤ 3*(K+ceilingN D) := by
  obtain ⟨v,hv⟩ := homogeneous D.hg h.time w.terminal
  have hp : Positive w.terminal := by
    filter_upwards [base_ae D.test w.ε w.l] with ξ he
    rw [terminal,he]
    exact mul_nonneg (div_nonneg w.l_pos.le w.ep.le) (D.pos ξ)
  have hn := (hv.restrict (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1)).positive D.hg hp
    (fun _ _ => Positive.zero _)
  filter_upwards [h.remainder hw hv ht,hn,Lp.coeFn_sub (X t).2 (v (T-t)),(h.scaled hw ht).2]
    with ξ he hb hc hd
  rw [hc,Pi.sub_apply] at he
  refine ⟨?_,?_⟩
  · rw [neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left ((abs_le.mp he).1.trans (sub_le_self _ hb)) w.ep.le
  exact (le_div_iff₀' w.ep).mp ((le_abs_self _).trans hd)

end Shot

theorem force_snd (Y : E g) :
    ∀ᵐ ξ ∂dx g, (w.params.force Y).2 ξ = D.threshold * D.N ξ * Y.1 ξ -
      (w.l * D.N ξ * slope (Y.1 ξ) - w.β*((exterior g).indicator (fun _ => 1) ξ)*Y.1 ξ -
        w.ε*slope (Y.1 ξ)*Y.2 ξ) := by
  filter_upwards [Lp.coeFn_sub (D.threshold • D.mulN Y.1) (w.params.load Y),
    Lp.coeFn_smul D.threshold (D.mulN Y.1),D.mulN_ae Y.1,w.params.load_ae Y] with ξ ha hb hc hd
  change (D.threshold • D.mulN Y.1-w.params.load Y) ξ = _
  rw [ha,Pi.sub_apply,hb,Pi.smul_apply,smul_eq_mul,hc,← mul_assoc,hd]
  rfl

theorem force_fst_dist (Y Z : E g) :
    ‖(w.params.force Y-w.params.force Z).1‖ ≤ w.ε*‖(Y-Z).1‖ := by
  change ‖-(w.ε • Shape Y.1) - -(w.ε • Shape Z.1)‖ ≤ _
  rw [neg_sub_neg, norm_sub_rev,← smul_sub,norm_smul_of_nonneg w.ep.le]
  apply mul_le_mul_of_nonneg_left _ w.ep.le
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (Shape Y.1) (Shape Z.1),Shape_ae Y.1,Shape_ae Z.1,
    Lp.coeFn_sub Y.1 Z.1] with ξ ha hb hc hd
  rw [ha,Prod.fst_sub,hd,Pi.sub_apply,Pi.sub_apply,hb,hc,Real.norm_eq_abs,Real.norm_eq_abs]
  exact shape_dist _ _

end Datum.Well
end HeatSelection.Switch
