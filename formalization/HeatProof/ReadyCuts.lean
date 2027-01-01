module

public import HeatProof.RemoteDecay

/-!
# Uniform conditions for comparisons of two long minimizers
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


structure Ready (h : P.Prepared w) (T : ℝ) : Prop where
  first : P.first ≤ P.span w T
  last : P.last ≤ P.span w T
  length : P.length ≤ P.span w T
  small : |attenuation P w T| ≤ 1/2
  absorb : h.fraction T ≤ 1/2
  near : ∀ X, h.Frame T X → ∀ b : Bool, h.Departure b (h.left T X) →
    h.fraction T ≤ |(h.left T X).2|

theorem ready : ∀ᶠ T in atTop, h.Ready T := by
  have ht := P.span_lim w
  have hc : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [ht.eventually (eventually_ge_atTop P.first),
    ht.eventually (eventually_ge_atTop P.last),ht.eventually (eventually_ge_atTop P.length),
    (attenuation_zero P w).eventually_le_const hc,h.fraction_lim.eventually_le_const hc,
    h.fraction_tiny (half_pos P.cpos)] with T hl hr ht hi hh he
  refine ⟨hl,hr,ht,hi,hh,?_⟩
  intro X i b hd
  rw [abs_of_pos hd.positive]
  linarith only [hd.angle,he X i b]

namespace Linked
variable {h} {R M : ℝ} (i : h.Linked T R X Y) (hr : h.Ready T)
include i hr

theorem remove (hm : 0 ≤ M)
    (hh : EntryBound P.L X Y (h.left T X) (h.left T Y) (R+M)) :
    EntryBound P.L X Y (h.left T X) (h.left T Y) (2*M) := by
  apply hh.mono
  linarith only [i.remote_bound hr.last hr.small hh,
    mul_le_mul_of_nonneg_right hr.absorb (add_nonneg i.nonneg hm)]

theorem outer (hx : P.R/2 < ‖h.left T X‖) :
    EntryBound P.L X Y (h.left T X) (h.left T Y)
      (2*(|h.value T X-h.value T Y|/P.e)) := by
  apply i.remove hr (div_nonneg (abs_nonneg _) P.epos.le)
  have he := i.one.regular_estimate hr.first i.entry (i.one.left_speed hx)
  rwa [i.same,sub_self,norm_zero,zero_add] at he

theorem angular (hx : ‖h.left T X‖ ≤ P.R) (hy : ‖h.left T Y‖ ≤ P.R) :
    EntryBound P.L X Y (h.left T X) (h.left T Y)
      (2*(|(h.left T X).2-(h.left T Y).2|/P.angle)) := by
  apply i.remove hr (div_nonneg (abs_nonneg _) P.cpos.le)
  have he := h.angle i.entry hr.length (hx.trans h.narrow.within) (hy.trans h.narrow.within)
  rwa [i.same,sub_self,norm_zero,zero_add] at he

end Linked

end Prepared

end Settings

end Datum
end HeatSelection.Switch
