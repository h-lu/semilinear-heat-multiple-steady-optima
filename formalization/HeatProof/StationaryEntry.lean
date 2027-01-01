module

public import HeatProof.CutConvergence

/-!
# A stationary comparison with no terminal condition imposed on the steady point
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


theorem stationary_arm (b : Bool) (s : ℝ) :
    h.h.Arm P.τ s (fun _ => w.point b) (w.location b,0) := by
  refine ⟨P.tpos,Arc.stationary (h.h.fit.steady b),
    h.h.leg (convex_Icc _ _) ?_,fun t _ => ?_⟩
  · intro t _
    rw [h.h.flight_fixed]
    exact (h.h.incoming_well b).inside
  rw [shadow,h.h.flight_fixed,h.h.restore_point,sub_self,norm_zero]
  exact mul_nonneg (tracker_pos P.b P.d P.δ P.apos P.tpos).le (Real.exp_pos _).le

include h in
theorem site_small (b : Bool) : ‖(w.location b,(0:ℝ))‖ ≤ P.R := by
  apply max_le
  · cases b
    · simpa [Well.location] using P.rpos.le
    simpa [Well.location,Real.norm_eq_abs,abs_of_pos w.d_pos] using h.narrow.scale
  simpa using P.rpos.le

namespace Frame
variable {h} (i : h.Frame T X)
include i

theorem stationary (b : Bool) (hs : 0 ≤ s) (ht : s ≤ P.span w T) :
    h.h.Entry K P.L P.τ P.θ s (P.remote s) X (fun _ => w.point b)
      (h.left T X) (w.location b,0) := by
  have ha := i.near ht
  unfold span at ht
  refine ⟨P.lpos.le,hs,(i.strip.left hs (by linarith only [ht])).together
    (h.stationary_arm b s) h.rates,fun z => ?_⟩
  have hj : Icc 0 (P.L+s) ⊆ Icc 0 T := Icc_subset_Icc_right ha
  refine ⟨_,(((i.best.motion.ref.mono hj).sub (Arc.stationary (w.point_graph b))).smul z),
    fun t ht => ?_⟩
  have hu := (i.best.toShot.sector h.slim (hj ht) (w.point b)).scale (-z)
  rw [neg_smul,← smul_neg,neg_sub,neg_smul,← smul_neg,neg_sub] at hu
  exact hu

end Frame

end Prepared

end Settings

end Datum
end HeatSelection.Switch
