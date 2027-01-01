module

public import HeatProof.ShiftLines

/-!
# Uniform constants for the two threshold graphs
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


open Prepared

def anchorFactor := 2*(1+lip P*‖ones g‖)
def cone := max K (1+size g*P.anchorFactor)
def displacement (w : D.Well) := w.d/P.anchorFactor

theorem anchor_large : 1 ≤ P.anchorFactor := by
  unfold anchorFactor
  linarith only [mul_nonneg (lip_pos P).le (norm_nonneg (ones g))]

theorem anchor_pos : 0 < P.anchorFactor := one_pos.trans_le P.anchor_large

theorem displacement_pos (w : D.Well) : 0 < P.displacement w := div_pos w.d_pos P.anchor_pos

theorem displacement_le (w : D.Well) : P.displacement w ≤ w.d :=
  div_le_self w.d_pos.le P.anchor_large

theorem displacement_eq (w : D.Well) : P.displacement w * P.anchorFactor = w.d :=
  div_mul_cancel₀ _ P.anchor_pos.ne'

theorem cone_large : 1 ≤ P.cone :=
  (le_add_of_nonneg_right (mul_pos (size_pos D.hg) P.anchor_pos).le).trans (le_max_right _ _)

theorem cone_bound : K ≤ P.cone := le_max_left _ _

structure Oriented (P : Settings D K) (A : ℝ) (w : D.Well) : Prop extends P.Prepared w where
  large : 1 ≤ K
  slope_pos : 0 < A
  close : 2*w.d < A
  inner : 4*w.d < P.R
  bounded : Datum.size g*w.d+w.d ≤ 1
  low : D.amplitude/2*w.ε ≤ w.d
  high : w.d ≤ 2*D.amplitude*w.ε
  distinguishes : P.Separates P.cone A w

theorem oriented (hK : 1 ≤ K) (hp : ForSmall P.Prepared) :
    ∃ A : ℝ, 0 < A ∧ ForSmall (P.Oriented A) := by
  obtain ⟨A,hA,hsep⟩ := P.separation (zero_le_one.trans P.cone_large)
  obtain ⟨e,he,hh⟩ := hp.and hsep
  refine ⟨A,hA,forSmall fun W h => ?_⟩
  have hi := h.scale.const_mul 2
  have hj := h.scale.const_mul 4
  have hu := (h.scale.const_mul (size g)).add h.scale
  rw [mul_zero] at hi hj
  rw [mul_zero,add_zero] at hu
  have hl := h.amplitude.eventually_const_le (half_lt_self D.amplitude_pos)
  have hr := h.amplitude.eventually_le_const
    (show D.amplitude < 2*D.amplitude by linarith only [D.amplitude_pos])
  filter_upwards [hi.eventually_lt_const hA,hj.eventually_lt_const P.rpos,
    hu.eventually_le_const one_pos,hl,hr,
    (show Tendsto (fun n => (W n).ε) atTop (𝓝 0) from h.small).eventually_lt_const he]
    with n ha hb hc hd hf hw
  exact ⟨(hh _ hw).1,hK,hA,ha,hb,hc,(le_div_iff₀ (W n).ep).mp hd,
    (div_le_iff₀ (W n).ep).mp hf,(hh _ hw).2⟩

end Settings

end Datum
end HeatSelection.Switch
