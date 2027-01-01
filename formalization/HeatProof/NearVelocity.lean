module

public import HeatProof.SmallDynamics

/-!
# A strict velocity coordinate on every vertical line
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

namespace Gentle
variable {h} {η : ℝ} (u : h.Gentle η)
include u


theorem speed (hq : |q| ≤ h.extent) (v : ℝ) :
    |(h.dynamics (q,v)).1-v| ≤ η*(|wellsProduct w q|+|v|) :=
  (max_le_iff.mp (u.close hq v)).1

theorem acceleration (hq : |q| ≤ h.extent) (v : ℝ) :
    |(h.dynamics (q,v)).2| ≤ η*(|wellsProduct w q|+|v|) := by
  have hh := (max_le_iff.mp (u.close hq v)).2
  simpa only [Prod.snd_sub,sub_zero,Real.norm_eq_abs] using hh

theorem speed_diff (q v r s : ℝ) :
    |(h.dynamics (q,v)).1-(h.dynamics (r,s)).1-(v-s)| ≤ η*max |q-r| |v-s| := by
  have hh := (max_le_iff.mp (u.difference (q,v) (r,s))).1
  simpa only [Prod.fst_sub,Prod.snd_sub,phase_nil,Prod.norm_def,Real.norm_eq_abs] using hh

theorem speed_secant (q : ℝ) (hv : s ≤ v) :
    (v-s)/2 ≤ (h.dynamics (q,v)).1-(h.dynamics (q,s)).1 ∧
      (h.dynamics (q,v)).1-(h.dynamics (q,s)).1 ≤ 2*(v-s) := by
  have hh := u.speed_diff q v q s
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),abs_of_nonneg (sub_nonneg.mpr hv)] at hh
  have he := mul_le_mul_of_nonneg_right u.small (sub_nonneg.mpr hv)
  constructor <;> linarith only [hv,abs_le.mp hh,he]

theorem speed_mono (q : ℝ) : StrictMono (fun v => (h.dynamics (q,v)).1) := by
  intro s v hv
  exact sub_pos.mp ((half_pos (sub_pos.mpr hv)).trans_le (u.speed_secant q hv.le).1)

theorem force_close (hq : |q| ≤ h.extent) (v : ℝ) :
    |h.density (q,v)*(h.dynamics (q,v)).1-D.inertia*v| ≤
      4*D.inertia*η*(|wellsProduct w q|+|v|) := by
  rw [show h.density (q,v)*(h.dynamics (q,v)).1-D.inertia*v =
    h.density (q,v)*((h.dynamics (q,v)).1-v)+(h.density (q,v)-D.inertia)*v by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (h.density_pos _)]
  have hj := D.inertia_pos
  have hp := u.pos
  linarith only [mul_le_mul (h.density_range (q,v)).2 (u.speed hq v)
    (abs_nonneg _) (by positivity),mul_le_mul_of_nonneg_right (u.area (q,v)) (abs_nonneg v),
    mul_nonneg (mul_pos hj hp).le (abs_nonneg (wellsProduct w q))]

end Gentle

end Datum.Bounds.Patch
end HeatSelection.Switch
