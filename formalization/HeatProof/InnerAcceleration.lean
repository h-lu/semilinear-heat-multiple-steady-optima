module

public import HeatProof.ExitEstimates

/-!
# Local estimates at a smaller radius without changing the invariant graph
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

variable {η c A B R ξ : ℝ}


structure Inner (h : Patch m w d a δ) (R ξ : ℝ) : Prop where
  pos : 0 < R
  size : R ≤ h.extent
  scale : w.d ≤ R
  small : 0 < ξ
  acceleration : ∀ ⦃q v⦄, |q| ≤ R → |v| ≤ R →
    |(h.dynamics (q,v)).2| ≤ ξ*(|wellsProduct w q|+|v|)

theorem inner_line (hp : w.Fitted d A δ) (hq : |q| ≤ h.extent) (hz : |q| * b.extent ≤ A) :
    ‖h.dynamics (q,0)‖ ≤ (6*‖coords D‖*(3*b.extent^2*w.params.K A))*|wellsProduct w q| := by
  let Z := w.chord (-q)
  have he : Graph D.ref Z (w.residual (-q)-h.planeLift.field Z) := by
    rw [h.fit.toValid.agree (h.valid.fits.chord_inside (h.chord_in hq))]
    exact w.chord_dynamics _
  have hh := h.valid.fits.chord_residual hp (z := -q) (by rwa [abs_neg])
  rw [show -q*(-q-w.d)=wellsProduct w q by unfold wellsProduct;ring] at hh
  rw [dynamics,w.chart_chord]
  apply (w.unchart_size h.first h.second _).trans
  apply (mul_le_mul_of_nonneg_left (h.planeLift.reduced_residual he) (by norm_num : (0:ℝ) ≤ 3)).trans
  linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg (coords D))]


theorem inner_of_cut (hp : w.Fitted d A δ) (hu : A ≤ a) (hR : 0 < R)
    (hr : widthFactor b d δ*R ≤ A) (hs : w.d ≤ R) (hx : 0 < ξ)
    (hl : perturbation d δ A w ≤ ξ)
    (hk : 6*‖coords D‖*(3*b.extent^2*w.params.K A) ≤ ξ) :
    h.Inner R ξ := by
  have hw : 0 < widthFactor b d δ := by linarith only [width_large b d δ]
  have he : R ≤ h.extent := (le_div_iff₀' hw).mpr (hr.trans hu)
  refine ⟨hR,he,hs,hx,?_⟩
  intro q v hq hv
  have hb : b.extent ≤ widthFactor b d δ := by
    unfold widthFactor
    linarith only [abs_nonneg (Sheet.smoothFactor d δ)]
  have hz : |q| * b.extent ≤ A := by
    rw [mul_comm]
    exact (mul_le_mul hb hq (abs_nonneg _) hw.le).trans hr
  have hi (r : ℝ) (hy : |r| ≤ R) : PairBound (h.restore (q,r)) A :=
    h.inner_bound ((mul_le_mul_of_nonneg_left
      (show ‖(q,r)‖ ≤ R from max_le hq hy) hw.le).trans hr)
  have h₁ := (h.inner_error hp.positive.le hu (hi v hv) (hi 0 (by simpa using hR.le))).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have h₂ := (h.inner_line hp (hq.trans he) hz).trans
    (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  have h₃ := (norm_snd_le _).trans h₁
  simp only [Prod.snd_sub,phase_nil,sub_zero,Prod.norm_def,Prod.fst_sub,sub_self,
    norm_zero,Real.norm_eq_abs,max_eq_right (abs_nonneg v)] at h₃
  have h₄ : |(h.dynamics (q,0)).2| ≤ ξ*|wellsProduct w q| := (norm_snd_le _).trans h₂
  linarith only [h₃,h₄,abs_sub_abs_le_abs_sub (h.dynamics (q,v)).2 (h.dynamics (q,0)).2]

end Datum.Bounds.Patch
end HeatSelection.Switch
