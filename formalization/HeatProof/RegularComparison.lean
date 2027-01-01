module

public import HeatProof.LinkedBounds

/-!
# Uniform comparison along any two sequences with a regular limiting entry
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

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i


theorem compared (j : h.Runs F W) (hu : ∀ n, (Z n 0).1 = u) (hv : ∀ n, (W n 0).1 = u)
    (hne : (h.trace u).2 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, h.Compared (F n) (Z n) (W n) C := by
  have hx := i.left_lim hu
  have hy := j.left_lim hv
  have hf := i.long.eventually h.ready
  rcases lt_or_ge ‖h.trace u‖ P.R with hr|hr
  swap
  · refine ⟨2/P.e,div_pos two_pos P.epos,?_⟩
    filter_upwards [hf,hx.norm.eventually_const_lt ((half_lt_self P.rpos).trans_le hr)]
      with n ht hn
    obtain ⟨R,hi⟩ := (i.frame n).link (j.frame n) ((hu n).trans (hv n).symm)
    exact hi.compared_outer ht hn
  have hi := h.trace_incoming (show BoundedBy u K by rw [← hu 0];exact (i.frame 0).best.state)
  have hp := h.flat.above (show |(h.trace u).1| ≤ h.h.extent from (norm_fst_le _).trans hi.inside)
    (show |(h.trace u).2| ≤ h.h.extent from (norm_snd_le _).trans hi.inside) hi.energy.ge
  have ht := (hx.fst_nhds.mul (hx.fst_nhds.add_const w.d)).abs
  have he := hx.snd_nhds.abs.const_mul (2*ratio P.m)
  have ha := abs_pos.mpr hne
  have hb := mul_pos (ratio_pos P.m) ha
  have hs := hy.snd_nhds.mul hx.snd_nhds
  refine ⟨priceFactor P/(|(h.trace u).2|/2),div_pos (priceFactor_pos P) (half_pos ha),?_⟩
  filter_upwards [hf,hx.norm.eventually_le_const hr,hy.norm.eventually_le_const hr,
    (ht.eventually_lt he (hp.trans_lt (by linarith only [hb]))),
    hs.eventually_const_le (mul_self_pos.mpr hne),
    hx.snd_nhds.abs.eventually_const_le (half_lt_self ha),
    (h.fraction_lim.comp i.long).eventually_le_const (half_pos ha)]
    with n hT h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨R,hj⟩ := (i.frame n).link (j.frame n) ((hu n).trans (hv n).symm)
  exact hj.compared_inner hT ⟨h₁,h₂,h₃.le,h₄,(half_pos ha).trans_le h₅,h₆.trans h₅⟩
    (half_pos ha) h₅

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
