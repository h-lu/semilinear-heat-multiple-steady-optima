module

public import HeatProof.ShotVariation

/-!
# State growth and a two-time bound for the neutral component of a variation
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
variable {D : Datum g} {K T L U C R M a b s t r z l : ℝ} {w : D.Well}
    {X Y F : ℝ → E g} {S I : Set ℝ}

namespace Variation
variable (h : Variation D K ε S X F)
include h


theorem growth (hi : Icc s t ⊆ S) (ht : s ≤ t) (hm : ∀ r ∈ Icc s t, ‖X r‖ ≤ M) :
    ‖(X t).1‖^2 ≤ ‖(X s).1‖^2 + 4*M^2*(t-s) := by
  have hh : -4*M^2*(t-s) ≤ (-stateForm g) (X t) (X t)-(-stateForm g) (X s) (X s)+
      0*(D.read (X t)-D.read (X s)) := by
    apply h.test hi ht
    intro r y hr hg
    have hs := h.sector _ (hi hr)
    have he := D.state_lower hg
    rw [Prod.fst_sub,inner_sub_right] at he
    have hx := hm r hr
    have hf := hs.state.trans (mul_le_of_le_one_left (norm_nonneg _) hs.unit)
    have hz := (real_inner_le_norm (X r).1 (F r).1).trans
      (mul_le_mul (norm_fst_le _) hf (norm_nonneg _) (norm_nonneg _))
    simp only [rateForm,neg_apply,stateForm_eq,zero_mul,add_zero]
    rw [real_inner_comm (X r).1 y.1]
    linarith only [he,hz,pow_le_pow_left₀ (norm_nonneg _) hx 2]
  simp only [neg_apply,stateForm_eq,real_inner_self_eq_norm_sq,zero_mul,add_zero] at hh
  linarith only [hh]

end Variation

namespace Current
variable (j : Current D K)

def B (x : E g) := j.form x x

theorem pos : 0 < j.C := lt_of_lt_of_le one_pos j.large

theorem continuous : Continuous j.B :=
  (j.form.continuous.clm_apply continuous_id)

variable (h : Variation D K ε S X F)
include h

theorem polar (hi : Icc s t ⊆ S) (ht : s ≤ t)
    (hl : ∀ r ∈ Icc s t, l ≤ ‖D.transverse (X r)‖^2-j.C*ε*‖X r‖^2) (z : ℝ) :
    (l-z^2)*(t-s) ≤ j.B (X t)-j.B (X s)-2*z*(D.read (X t)-D.read (X s)) := by
  rw [sub_eq_add_neg _ (2*z*_ : ℝ),← neg_mul]
  apply h.test hi ht
  intro r y hr hg
  have he := j.rate hg (h.sector r (hi hr))
  linarith only [he,hl r hr,sq_nonneg (D.read y-z),sq_nonneg ‖F r‖]

theorem increase (hi : Icc s t ⊆ S) (ht : s ≤ t)
    (hl : ∀ r ∈ Icc s t, l ≤ ‖D.transverse (X r)‖^2-j.C*ε*‖X r‖^2) :
    l*(t-s) ≤ j.B (X t)-j.B (X s) := by
  simpa using j.polar h hi ht hl 0

theorem neutral (hi : Icc s t ⊆ S) (ht : s ≤ t)
    (hl : ∀ r ∈ Icc s t, l ≤ ‖D.transverse (X r)‖^2-j.C*ε*‖X r‖^2) :
    (D.read (X t)-D.read (X s))^2 ≤ (j.B (X t)-j.B (X s)-l*(t-s))*(t-s) := by
  rcases ht.eq_or_lt with rfl|hs
  · simp
  let z := (D.read (X t)-D.read (X s))/(t-s)
  have he := j.polar h hi ht hl z
  have hz : z*(t-s) = D.read (X t)-D.read (X s) := div_mul_cancel₀ _ (sub_pos.mpr hs).ne'
  rw [← hz] at he ⊢
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ht)]

end Current

end Datum
end HeatSelection.Switch
