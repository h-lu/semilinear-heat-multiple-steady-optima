module

public import HeatProof.HamiltonEquations

/-!
# Small Lipschitz perturbation of the central nilpotent operator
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


theorem phase_nil (x : Spectral.Phase) : nilpotent x = (x.2,0) := rfl

theorem shear (w : D.Well) (x : Spectral.Phase) :
    ‖nilpotent (w.chart x)-w.chart (nilpotent x)‖ ≤ 2*‖w.heading-horizontal‖*‖x‖ := by
  have hh : nilpotent (w.chart x)-w.chart (nilpotent x) =
      (x.1*w.heading.2) • horizontal-x.2 • (w.heading-horizontal) := by
    obtain ⟨q,v⟩ := x
    simp only [phase_nil,w.chart_apply,horizontal,Prod.ext_iff,Prod.fst_sub,
      Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    constructor <;> ring
  rw [hh]
  apply (norm_sub_le _ _).trans
  have he : ‖w.heading.2‖ ≤ ‖w.heading-horizontal‖ := by
    rw [Prod.norm_def,Prod.snd_sub,horizontal,sub_zero]; exact le_max_right _ _
  rw [norm_smul,norm_smul,horizontal_norm,mul_one,norm_mul]
  have hi : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
  have hj : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  linarith only [mul_le_mul hi he (norm_nonneg _) (norm_nonneg _),
    mul_le_mul_of_nonneg_right hj (norm_nonneg (w.heading-horizontal))]

def perturbation (d : Decay D) (δ a : ℝ) (w : D.Well) :=
  3*(3*(‖coords D‖*w.params.L a*(2*d.coeff δ))+2*‖w.heading-horizontal‖)

theorem dynamical_error (x y : Spectral.Phase) :
    ‖h.dynamics x-h.dynamics y-nilpotent (x-y)‖ ≤ perturbation d δ a w*‖x-y‖ := by
  have he := w.unchart_size h.first h.second
    (w.chart (h.dynamics x-h.dynamics y-nilpotent (x-y)))
  rw [w.unchart_chart h.head,map_sub w.chart,map_sub w.chart,h.forward,h.forward] at he
  apply he.trans
  have hh := h.planeLift.perturb_bound (w.chart x) (w.chart y)
  rw [← map_sub w.chart] at hh
  have hm := h.planeLift.nonneg
  have hn := one_pos.trans_le (d.coeff_large h.fit.pos)
  have hj := hh.trans (mul_le_mul_of_nonneg_left (w.chart_size h.length _) (by positivity))
  have hb := norm_sub_le_norm_sub_add_norm_sub
    (h.planeLift.reduced (w.chart x)-h.planeLift.reduced (w.chart y))
    (nilpotent (w.chart (x-y))) (w.chart (nilpotent (x-y)))
  unfold perturbation
  linarith only [hb,hj,shear w (x-y)]

theorem perturbation_lim (d : Decay D) (δ : ℝ) :
    Tendsto (fun z => perturbation d δ z.1 z.2) D.localizing (𝓝 0) := by
  have he := ((((D.L_lim.const_mul ‖coords D‖).mul_const (2*d.coeff δ)).const_mul 3).add
    ((D.heading_lim.sub (tendsto_const_nhds (x := horizontal))).norm.const_mul 2)).const_mul 3
  simpa only [sub_self,norm_zero,mul_zero,zero_mul,zero_add,perturbation] using he

end Datum.Bounds.Patch
end HeatSelection.Switch
