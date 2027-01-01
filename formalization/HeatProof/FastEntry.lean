module

public import HeatProof.EntryCone

/-!
# Energy and velocity estimates for all long optima at either threshold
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

theorem departures (hu : BoundedBy u K) (he : h.sigma u = w.location b) :
    ∀ᶠ T in atTop, ∀ X, h.Frame T X → (X 0).1 = u → h.Departure b (h.left T X) := by
  have hh := h.trace_at hu he
  have ht : ‖h.trace u‖ < P.R := by rw [hh];exact h.site_interior b
  filter_upwards [h.around hu (A := {x | ‖x‖ < P.R})
    (continuous_norm.continuousAt (gt_mem_nhds ht)) univ_mem,
    h.negligible (show 0 < (1:ℝ)/2 by norm_num),
    (P.span_lim w).eventually (eventually_ge_atTop P.length)] with T hx hs ht' X i hv
  have hr : ‖h.left T X‖ < P.R := (hx X i hv).1
  have hi := i.against_limit hu hv ht' hr.le ht
  rw [hh,sub_zero] at hi
  refine i.launch hr.le ?_
  have hk := (le_div_iff₀ P.cpos).mp (sub_le_iff_le_add'.mpr hi)
  linarith only [hk,mul_le_mul_of_nonneg_left (hs X i b) P.cpos.le]

theorem Frame.increases {h : P.Prepared w} (i : h.Frame T X) (he : 0 < h.value T X) :
    StrictMonoOn (fun t => (h.phase T X t).1) (P.zone w T) :=
  i.leg.increasing h.flat i.stop (i.right_value.symm ▸ he) i.right_vel

theorem Frame.rising {h : P.Prepared w} (i : h.Frame T X) (he : 0 < h.value T X)
    (ht : t ∈ P.zone w T) : 0 < (h.phase T X t).2 :=
  i.leg.vel_pos h.flat i.stop (i.right_value.symm ▸ he) i.right_vel ht

theorem Frame.falling {h : P.Prepared w} (i : h.Frame T X) (hv : (h.left T X).2 < 0) :
    h.value T X < 0 := by
  rcases lt_trichotomy (h.value T X) 0 with hl|he|hl
  · exact hl
  · obtain ⟨r,hr,he'⟩ := i.leg.convex.isPreconnected.intermediate_value i.start i.stop
      i.leg.cont.snd.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hv.le,i.right_vel.le⟩)
    exact (i.right_vel.ne' (i.leg.fixed_velocity h.flat hr ((i.conserve hr).trans he)
      he' (P.finish w T))).elim
  exact (hv.not_ge (i.rising hl i.start).le).elim

end Prepared

end Settings

end Datum
end HeatSelection.Switch
