module

public import HeatProof.OrdinaryTiming

/-!
# One regular endpoint and one fast endpoint give the doubled exponent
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


def fastRead (x : Spectral.Phase) (A : ℝ) :=
  2*(rightLog (h.h.passWeight false) (h.h.flight h.goal (-A)).1-
    clockRead (h.h.passWeight false*h.limitRatio x) x.1+
    w.rate false*elapsed P w 0 A)

theorem exceptional_time (hs : h.sigma u = 0) (hd : h.Direction u x) :
    h.Timing u 2 (h.fastRead x) := by
  intro F Z i hz
  have hp := h.flat.pass_pos false
  have hl := i.vanish hz hs
  have he : -w.d < h.sigma u := hs.symm ▸ neg_neg_of_pos w.d_pos
  apply centered_approximation (k := 2) (r := w.rate false) (M := h.h.passConstant false (h.entryGap u))
    (y := fun _ n => (h.left (F n) (Z n)).1)
    (z := fun A n => (h.phase (F n) (Z n) (P.finish w (F n)-A)).1)
    (D := fun A => elapsed P w 0 A)
    (l := fun _ => 0)
    (p := fun _ => clockRead (h.h.passWeight false*h.limitRatio x) x.1)
    two_pos hp i.energy (i.positive hz hs.le) tendsto_const_nhds h.return_zero.fst_nhds
  filter_upwards [eventually_ge_atTop 0] with A ha
  refine ⟨h.behind_pos (neg_nonpos.mpr ha),hl.fst_nhds,(i.leave_lim A).fst_nhds,?_,?_⟩
  · apply (i.read_limit hz hs hd hp).congr
    intro n
    simp only [initialRead,one_div,sub_self,zero_mul,sub_zero]
  filter_upwards [i.single_cross hz he hs.le ha le_rfl,i.positive hz hs.le] with n hn hm
  rw [abs_of_pos hm,add_zero] at hn
  refine ⟨P.L,P.finish w (F n)-A,?_,hn⟩
  rw [elapsed_eq,add_zero]

def multiplier (u : H g) := if h.sigma u = 0 then (2:ℝ) else 1

theorem multiplier_pos (u : H g) : 0 < h.multiplier u := by
  unfold multiplier
  split <;> norm_num

theorem timing (hu : BoundedBy u K) (hs : -w.d < h.sigma u) :
    ∃ q, h.Timing u (h.multiplier u) q := by
  unfold multiplier
  rcases lt_trichotomy (h.sigma u) 0 with hl|he|hr
  · rw [ite_eq_right hl.ne]
    exact ⟨_,h.crossing_time hu hs hl⟩
  · rw [ite_eq_left he]
    obtain ⟨x,hx⟩ := h.direction hu he
    exact ⟨_,h.exceptional_time he hx⟩
  rw [ite_eq_right hr.ne']
  exact ⟨_,h.turning_time hu hr⟩

end Prepared

end Settings

end Datum
end HeatSelection.Switch
