module

public import HeatProof.StationaryEntry

/-!
# The selected incoming point at either steady initial state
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


theorem trace_site (b : Bool) (hu : BoundedBy (w.site b) K) :
    h.trace (w.site b) = (w.location b,0) := by
  obtain ⟨F,Z,i,hi,hx,_⟩ := h.selected hu
  have ha := (P.span_lim w).comp i.long
  have hb := P.remote_lim.comp ha
  let y : Spectral.Phase := (w.location b,0)
  let x := h.trace (w.site b)
  have hy : h.h.Incoming y := h.h.incoming_well b
  have hh := hx.sub (tendsto_const_nhds (x := y))
  refine sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
  rcases lt_or_ge ‖x‖ P.R with hr|hr
  · have hl := hb.add ((hh.snd_nhds.abs).div_const P.angle)
    rw [zero_add] at hl
    have he : ‖x-y‖ ≤ (0+|x.2-y.2|)/P.angle := by
      rw [zero_add]
      refine le_of_tendsto_of_tendsto hh.norm hl ?_
      filter_upwards [ha.eventually (eventually_ge_atTop P.length),
        hx.norm.eventually_le_const hr] with n hn hs
      have he := (i.frame n).stationary b (P.length_pos.le.trans hn) le_rfl
      have hv := (h.angle he hn (hs.trans h.narrow.within)
        ((h.site_small b).trans h.narrow.within)).2
      rw [hi n,show (w.point b).1=w.site b by rfl,sub_self,norm_zero,zero_add] at hv
      exact hv
    simpa only [mul_zero] using
      h.narrow.absorb h.flat P.cpos (i.incoming hx) hy hr.le (h.site_small b) he
  have hl := hb.add (i.energy.abs.div_const P.e)
  rw [abs_zero,zero_div,zero_add] at hl
  refine le_of_tendsto_of_tendsto hh.norm hl ?_
  filter_upwards [ha.eventually (eventually_ge_atTop P.first),
    hx.norm.eventually (lt_mem_nhds ((half_lt_self P.rpos).trans_le hr))] with n hn hs
  have he := (i.frame n).stationary b (P.first_pos.le.trans hn) le_rfl
  have hv := (h.entry he hn (i.frame n).left_room ((i.frame n).left_speed hs)).2
  rw [hi n,show (w.point b).1=w.site b by rfl,sub_self,norm_zero,zero_add,
    (h.h.incoming_well b).energy,sub_zero] at hv
  exact hv

theorem trace_zero : h.trace 0 = 0 := h.trace_site false (origin P)

end Prepared

end Settings

end Datum
end HeatSelection.Switch
