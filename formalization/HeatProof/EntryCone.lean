module

public import HeatProof.EntryAtSite

/-!
# Strictly positive energy and velocity at the two exceptional entry positions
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
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}

namespace Prepared
variable {P} (h : P.Prepared w)


variable {b : Bool}

structure Departure (h : P.Prepared w) (b : Bool) (x : Spectral.Phase) : Prop where
  inside : ‖x‖ ≤ P.R
  positive : 0 < x.2
  angle : P.angle * ‖x-(w.location b,0)‖ ≤ 2*x.2
  energy : D.inertia/8*x.2^2 ≤ h.h.energy x

theorem Departure.crossing (hd : h.Departure b x) : 0 < h.h.energy x :=
  (mul_pos (div_pos D.inertia_pos (by norm_num)) (sq_pos_of_pos hd.positive)).trans_le hd.energy

theorem tilted (hx : ‖x‖ ≤ P.R) (b : Bool)
    (ha : P.angle*‖x-(w.location b,0)‖ ≤ 2*|x.2|) :
    D.inertia/8*x.2^2 ≤ |h.h.energy x| := by
  have hi : |w.location b| ≤ P.R := (norm_fst_le _).trans (h.site_small b)
  have hw : |wellsProduct w (w.location b)| ≤ 2*ratio P.m*|(0:ℝ)| := by
    cases b <;> simp [Well.location,wellsProduct]
  have he := h.narrow.tilt h.flat hi ((norm_fst_le _).trans hx)
    (by simpa using P.rpos.le) ((norm_snd_le _).trans hx) hw (by simp)
  rw [abs_zero,add_zero,sub_zero,h.h.well_energy,sub_zero] at he
  have hu : opening P.m P.ξ P.R*|x.1-w.location b| ≤ |x.2|/2 := by
    have hp := P.cpos
    have hv := mul_le_mul h.narrow.slope (show |x.1-w.location b| ≤ ‖x-(w.location b,0)‖ from
      norm_fst_le (x-(w.location b,0))) (abs_nonneg _) (by positivity)
    linarith only [hv,ha]
  have hm := mul_le_mul_of_nonneg_left hu (mul_nonneg D.inertia_pos.le (abs_nonneg x.2))
  have hh := congrArg (fun r => D.inertia*r) (sq_abs x.2)
  linarith only [hh,hm,he]

theorem Frame.launch {h : P.Prepared w} (i : h.Frame T X) (hx : ‖h.left T X‖ ≤ P.R)
    (ha : P.angle*‖h.left T X-(w.location b,0)‖ ≤ 2*|(h.left T X).2|) :
    h.Departure b (h.left T X) := by
  let x := h.left T X
  have hy := h.tilted hx b ha
  have hp := mul_pos P.cpos (i.misses_site b)
  have hv : 0 < |x.2| := by linarith only [ha,hp]
  have hh : 0 < h.h.energy x := by
    by_contra! he
    have hu := h.flat.below (show |x.1| ≤ h.h.extent from
      (norm_fst_le _).trans i.left_inside) (show |x.2| ≤ h.h.extent from
      (norm_snd_le _).trans i.left_inside) he
    have hb := h.narrow.prod_diff (show |x.1| ≤ P.R from (norm_fst_le _).trans hx)
      (show |w.location b| ≤ P.R from (norm_fst_le _).trans (h.site_small b))
    have hw : wellsProduct w (w.location b) = 0 := by cases b <;> simp [Well.location,wellsProduct]
    rw [hw,sub_zero] at hb
    have hj : 3*P.R*ratio P.m ≤ P.angle/4 :=
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) h.narrow.small.le)
        (ratio_pos _).le)).trans h.narrow.slope
    have hn : |x.1-w.location b| ≤ ‖x-(w.location b,0)‖ := norm_fst_le (x-(w.location b,0))
    change P.angle*‖x-(w.location b,0)‖ ≤ 2*|x.2| at ha
    linarith only [mul_le_mul_of_nonneg_left hb (ratio_pos P.m).le,hu,ha,hv,
      mul_le_mul hj hn (abs_nonneg _) (div_nonneg P.cpos.le (by norm_num))]
  have hz : 0 < x.2 := i.leg.vel_pos h.flat i.stop
    (i.right_value.symm ▸ (show 0 < h.value T X from hh)) i.right_vel i.start
  rw [abs_of_pos hh] at hy
  change P.angle*‖x-(w.location b,0)‖ ≤ 2*|x.2| at ha
  rw [abs_of_pos hz] at ha
  exact ⟨hx,hz,ha,hy⟩

end Prepared

end Settings

end Datum
end HeatSelection.Switch
