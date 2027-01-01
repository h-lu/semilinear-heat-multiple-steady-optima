module

public import HeatProof.GrowingPaths

/-!
# Control on symmetric intervals and decay of a remote boundary error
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
variable {D : Datum g} {B : Form g} {c z l R : ℝ}

namespace Decay
variable (d : Decay D) {δ M K : ℝ}


theorem cpos : 0 < d.C := one_pos.trans_le d.large

theorem edge_term (hM : 0 ≤ M) (hδ : δ ≤ d.k)
    {a : E g} (ha : ‖a‖ ≤ M*Real.exp (δ*l)) (hs : l-|t| ≤ s) (ht : |t| ≤ l) :
    Real.exp (-(2*d.k)*s)*‖a‖ ≤ M*Real.exp (δ*|t|)*Real.exp (-d.k*(l-|t|)) := by
  apply (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans
  rw [mul_left_comm,← Real.exp_add,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hM
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hs d.pos.le,
    mul_le_mul_of_nonneg_right hδ (sub_nonneg.mpr ht)]

theorem symmetric (h : Arc D.ref (Icc (-l) l) X f) (ho : FastOn D (Icc (-l) l) X)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hz : δ ≤ d.k)
    (he : ‖X (-l)‖ ≤ M*Real.exp (δ*l)) (he' : ‖X l‖ ≤ M*Real.exp (δ*l))
    (hf : ExpBound δ R f) (ht : |t| ≤ l) :
    ‖X t‖ ≤ d.C*(2*(M*Real.exp (δ*|t|)*Real.exp (-d.k*(l-|t|))) + R*Real.exp (δ*|t|)) := by
  have hh := d.bound h ho Subset.rfl (abs_le.mp ht)
    (mul_nonneg hf.nonneg (Real.exp_pos _).le) (fun r _ => hf.across hδ hz r t)
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ d.cpos.le
  rw [two_mul (M*Real.exp (δ*|t|)*Real.exp (-d.k*(l-|t|)))]
  exact add_le_add_left (add_le_add (d.edge_term (s := t - -l) hM hz he
    (by linarith only [neg_le_abs t]) ht) (d.edge_term (s := l - t) hM hz he'
    (by linarith only [le_abs_self t]) ht)) _

theorem remote (hM : 0 ≤ M) (hz : δ ≤ d.k) (hδ : 0 ≤ δ)
    (h : Arc D.ref (Icc (-l) l) X 0) (ho : FastOn D (Icc (-l) l) X)
    (he : ‖X (-l)‖ ≤ M*Real.exp (δ*l)) (he' : ‖X l‖ ≤ M*Real.exp (δ*l))
    (ht : |t| ≤ s) (hl : s ≤ l) :
    ‖X t‖ ≤ d.C*(2*(M*Real.exp (δ*s)*Real.exp (-d.k*(l-s)))) := by
  have hf : ExpBound δ 0 (0 : ℝ → E g) := by intro; simp
  have hi := d.symmetric h ho hM hδ hz he he' hf (ht.trans hl)
  rw [zero_mul,add_zero] at hi
  apply hi.trans
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ two_pos.le) d.cpos.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht hδ)) hM)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_sub_left ht _)
      (neg_nonpos.mpr d.pos.le))) (Real.exp_pos _).le (by positivity)

theorem vanish (M δ s : ℝ) :
    Tendsto (fun l => d.C*(2*(M*Real.exp (δ*s)*Real.exp (-d.k*(l-s))))) atTop (𝓝 0) := by
  have hh : Tendsto (fun l => d.k*(l-s)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-s) tendsto_id).const_mul_atTop d.pos
  simpa only [Function.comp_def,neg_mul,mul_zero] using
    (((Real.tendsto_exp_neg_atTop_nhds_zero.comp hh).const_mul (M*Real.exp (δ*s))).const_mul 2).const_mul d.C

end Decay

end Spectral
end HeatSelection.Switch
