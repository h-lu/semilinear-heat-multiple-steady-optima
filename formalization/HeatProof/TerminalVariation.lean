module

public import HeatProof.VariationRates

/-!
# Uniform control up to a common free terminal condition on a growing interval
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

namespace Current
variable (j : Current D K)


def price := 2*j.C*(1+‖D.axisPair‖^2)

theorem price_pos : 0 < j.price := by
  have hc := j.pos
  unfold price
  positivity

theorem split (D : Datum g) (x : E g) :
    ‖x‖^2 ≤ 2*(‖D.transverse x‖^2+(D.read x)^2*‖D.axisPair‖^2) := by
  have he := add_norm_sq (D.transverse x) (D.read x • D.axisPair)
  rwa [D.transverse_eq,sub_add_cancel,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at he

theorem residual (x : E g) (he : 0 ≤ ε) (hs : 2*j.C*ε ≤ 1)
    (hm : (D.read x)^2 ≤ M) :
    -(j.price*ε*M) ≤ ‖D.transverse x‖^2-j.C*ε*‖x‖^2 := by
  have hc := mul_nonneg j.pos.le he
  rw [price]
  linarith only [mul_le_mul_of_nonneg_left (split D x) hc,
    mul_le_mul_of_nonneg_right hs (sq_nonneg ‖D.transverse x‖),
    mul_le_mul_of_nonneg_left hm (mul_nonneg hc (sq_nonneg ‖D.axisPair‖)),
    mul_nonneg hc ((sq_nonneg _).trans hm)]

variable (h : Variation D K ε S X F)
include h

theorem free (hi : Icc s t ⊆ S) (ht : s ≤ t) (hx : (X t).2 = 0)
    (hs : 2*j.C*ε ≤ 1) (hl : 4*j.price*ε*(t-s)^2 ≤ 1) :
    j.B (X s) ≤ 4*j.price*ε*(t-s)*(D.read (X s))^2 := by
  have he := (h.sector _ (hi (left_mem_Icc.mpr ht))).pos
  have hc := j.price_pos
  have hn := sub_nonneg.mpr ht
  by_cases hb : j.B (X s) ≤ 0
  · exact hb.trans (by positivity)
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    ((D.read.continuous.comp_continuousOn (h.cont.mono hi)).pow 2)
  let M := (D.read (X u))^2
  have hM : 0 ≤ M := sq_nonneg _
  have hf (r) (hr : r ∈ Icc s t) := j.residual (X r) he.le hs (show (D.read (X r))^2 ≤ M from hm hr)
  have h₁ := j.neutral h ((Icc_subset_Icc_right hu.2).trans hi) hu.1
    (fun _ h' => hf _ (Icc_subset_Icc_right hu.2 h'))
  have h₂ := j.increase h ((Icc_subset_Icc_left hu.1).trans hi) hu.2
    (fun _ h' => hf _ (Icc_subset_Icc_left hu.1 h'))
  have h₃ : j.B (X t) ≤ 0 := j.terminal hx
  have h₄ : j.B (X u)-j.B (X s) - -(j.price*ε*M)*(u-s) ≤ j.price*ε*M*(t-s) := by
    linarith only [h₂,h₃,not_le.mp hb]
  have h₅ := h₁.trans (mul_le_mul h₄ (sub_le_sub_right hu.2 s) (sub_nonneg.mpr hu.1)
    (by positivity))
  have h₆ : M ≤ 4*(D.read (X s))^2 := by
    have h₇ : M ≤ 2*((D.read (X u)-D.read (X s))^2+(D.read (X s))^2) := by
      unfold M
      linarith only [sq_nonneg (D.read (X u)-2*D.read (X s))]
    linarith only [h₅,h₇,mul_le_mul_of_nonneg_right hl hM]
  linarith only [h₃,j.increase h hi ht hf,mul_le_mul_of_nonneg_left h₆
    (show 0 ≤ j.price*ε*(t-s) by positivity)]

end Current

end Datum
end HeatSelection.Switch
