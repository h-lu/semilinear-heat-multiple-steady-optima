module

public import HeatProof.SiteSeparation

/-!
# Comparison with the selected limiting entry at a prescribed well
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

include h in
theorem site_interior (b : Bool) : ‖(w.location b,(0:ℝ))‖ < P.R := by
  have hp := ratio_pos P.m
  have hh := (le_div_iff₀ (mul_pos two_pos hp)).mp P.inner
  have hd : w.d < P.R := by
    linarith only [h.size,hh,mul_le_mul_of_nonneg_left (ratio_ge P.m) P.bpos.le,P.bpos]
  have he := Oriented.location_in w b
  apply max_lt
  · rw [Real.norm_eq_abs,abs_of_nonpos he.2]
    exact (neg_le.mp he.1).trans_lt hd
  rw [norm_zero];exact P.rpos

theorem trace_at (hu : BoundedBy u K) (he : h.sigma u = w.location b) :
    h.trace u = (w.location b,0) := by
  have ht := h.trace_incoming hu
  have hv := h.flat.below (show |(h.trace u).1| ≤ h.h.extent from
    (norm_fst_le _).trans ht.inside) (show |(h.trace u).2| ≤ h.h.extent from
    (norm_snd_le _).trans ht.inside) ht.energy.le
  have hp : wellsProduct w (h.trace u).1 = 0 := by
    rw [show (h.trace u).1 = w.location b from he]
    cases b <;> simp [wellsProduct,Well.location]
  rw [hp,abs_zero,mul_zero,abs_nonpos_iff] at hv
  exact Prod.ext he hv

theorem Frame.against_limit {h : P.Prepared w} (i : h.Frame T X) (hu : BoundedBy u K)
    (hx : (X 0).1 = u) (hs : P.length ≤ P.span w T)
    (hi : ‖h.left T X‖ ≤ P.R) (ht : ‖h.trace u‖ < P.R) :
    ‖h.left T X-h.trace u‖ ≤ P.remote (P.span w T) + |(h.left T X).2-(h.trace u).2|/P.angle := by
  obtain ⟨F,Z,j,hj,hy,_⟩ := h.selected hu
  have hl := tendsto_const_nhds (x := h.left T X) (f := (atTop : Filter ℕ))
  apply le_of_tendsto_of_tendsto (hl.sub hy).norm
    (((hl.snd_nhds.sub hy.snd_nhds).abs.div_const P.angle).const_add _)
  filter_upwards [((P.span_lim w).comp j.long).eventually (eventually_ge_atTop (P.span w T)),
    hy.norm.eventually_le_const ht] with n hn hm
  have he := (i.compare_angle (j.frame n) hs (le_min le_rfl hn) hi hm).2
  rwa [hx,hj,sub_self,norm_zero,zero_add] at he

end Prepared

end Settings

end Datum
end HeatSelection.Switch
