module

public import HeatProof.AlignedDynamics

/-!
# Simultaneous smallness on the central box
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


variable {η : ℝ}

structure Gentle (h : Patch m w d a δ) (η : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1/100
  depth : 100*D.inertia*η ≤ m.coef
  change : perturbation d δ a w ≤ η
  residual : 6*‖coords D‖*(3*b.extent^2*w.params.K a) ≤ η
  area : ∀ x, |h.density x-D.inertia| ≤ D.inertia*η

theorem density_error (x : Spectral.Phase) :
    |h.density x-D.inertia| ≤
      2*(2*(Sheet.slopeFactor d δ*w.params.L a)^2)+|w.heading.1-1| * D.inertia := by
  let t := h.fit.toValid.area (w.chart x)
  have he : h.density x-D.inertia =
      w.heading.1*(t-D.inertia)+(w.heading.1-1)*D.inertia := by
    unfold density t;ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos h.head,abs_of_pos D.inertia_pos]
  exact add_le_add_left (mul_le_mul h.head_le (h.fit.toValid.area_bound _) (abs_nonneg _)
    two_pos.le) _

theorem gentle_lim (m : Margin b) (d : Decay D) (hδ : 0 < δ) (ht : 2*δ ≤ d.k)
    (he : 0 < η) (hm : η ≤ 1/100) (hd : 100*D.inertia*η ≤ m.coef) :
    ∀ᶠ z in D.localizing, ∃ h : Patch m z.2 d z.1 δ, h.Gentle η := by
  have hi := ((((D.L_lim.const_mul (Sheet.slopeFactor d δ)).pow 2).const_mul 2).const_mul 2).add
    ((D.heading_lim.fst_nhds.sub_const 1).abs.mul_const D.inertia)
  have hk := (D.K_lim.const_mul (3*b.extent^2)).const_mul (6*‖coords D‖)
  simp only [horizontal,sub_self,abs_zero,mul_zero,zero_mul,zero_pow (by norm_num : 2 ≠ 0),
    zero_add] at hi hk
  filter_upwards [patch_lim m d hδ ht,(perturbation_lim d δ).eventually_le_const he,
    hk.eventually_le_const he,hi.eventually_le_const (mul_pos D.inertia_pos he)] with z hz hp hs hj
  exact ⟨hz,he,hm,hd,hp,hs,fun x => (hz.density_error x).trans hj⟩

namespace Gentle
variable {h} (u : h.Gentle η)
include u

theorem difference (x y : Spectral.Phase) :
    ‖h.dynamics x-h.dynamics y-nilpotent (x-y)‖ ≤ η*‖x-y‖ :=
  (h.dynamical_error x y).trans (mul_le_mul_of_nonneg_right u.change (norm_nonneg _))

theorem close (hq : |q| ≤ h.extent) (v : ℝ) :
    ‖h.dynamics (q,v)-(v,0)‖ ≤ η*(|wellsProduct w q|+|v|) := by
  have hh := u.difference (q,v) (q,0)
  have heq : (q,v)-(q,0) = ((0,v) : Spectral.Phase) := by simp
  rw [heq,phase_nil,Prod.norm_def (0,v),norm_zero,Real.norm_eq_abs,max_eq_right (abs_nonneg _)] at hh
  have he := (h.dynamics_line hq).trans (mul_le_mul_of_nonneg_right u.residual (abs_nonneg _))
  rw [mul_add,add_comm]
  convert (norm_add_le (h.dynamics (q,v)-h.dynamics (q,0)-(v,0)) (h.dynamics (q,0))).trans
    (add_le_add hh he) using 2
  abel

end Gentle

end Datum.Bounds.Patch
end HeatSelection.Switch
