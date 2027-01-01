module

public import HeatProof.ControlSecant

/-!
# Bounds on the exact diagonal part of a difference of adjoint sources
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
namespace Datum.Well
variable {D : Datum g} (w : D.Well) {T R s t : ℝ} {x : H g} {y p : Path g} {u : Input g}

open Bounds
variable {K H₀ : ℝ} {X : ℝ → E g} {Y Z J F : E g}


def span (D : Datum g) (K : ℝ) := 1+8*(K+ceilingN D)

theorem span_large (D : Datum g) (hk : 0 ≤ K) : 1 ≤ span D K := by
  unfold span
  linarith only [hk,ceilingN_pos D]

namespace Shot
variable {w} (h : w.Shot K T X)
include h

theorem diagonal (hw : w.Slim) (ht : t ∈ Icc 0 T) (Y : E g) :
    ∀ᵐ ξ ∂dx g, ∃ A B : ℝ, -w.ε*span D K ≤ A ∧ A ≤ span D K ∧ |B| ≤ w.ε ∧
      (w.params.force Y-w.params.force (X t)).2 ξ =
        A*(Y-X t).1 ξ+B*(Y-X t).2 ξ := by
  filter_upwards [h.signed hw ht,w.force_snd Y,w.force_snd (X t),
    D.weight_bound.choose_spec.2,Lp.coeFn_sub (w.params.force Y).2 (w.params.force (X t)).2,
    Lp.coeFn_sub Y.1 (X t).1,Lp.coeFn_sub Y.2 (X t).2] with ξ hs hy hx hn hf ha hb
  let χ := (exterior g).indicator (fun _ => (1:ℝ)) ξ
  have hχ : χ ∈ Icc (0:ℝ) 1 := by
    by_cases he : ξ ∈ exterior g <;> simp [χ,he]
  obtain ⟨k,hk,he⟩ := slope_fraction (Y.1 ξ) ((X t).1 ξ)
  let A := D.threshold*D.N ξ + w.β*χ + (w.ε*(X t).2 ξ-w.l*D.N ξ)*k
  refine ⟨A,w.ε*slope (Y.1 ξ),?_,?_,?_,?_⟩
  · have h₁ := mul_le_of_le_one_right (mul_nonneg w.l_pos.le (D.pos ξ)) hk.2
    have h₂ := mul_le_mul_of_nonneg_right w.l_lt.le (D.pos ξ)
    have h₃ := mul_le_mul_of_nonneg_right hs.1 hk.1
    have h₄ := mul_le_of_le_one_right (mul_nonneg w.ep.le
      (show 0 ≤ 7*(K+ceilingN D) by linarith only [h.nn,ceilingN_pos D])) hk.2
    have h₅ : 7*(K+ceilingN D) ≤ span D K := by
      unfold span
      linarith only [h.nn,ceilingN_pos D]
    unfold A
    linarith only [h₁,h₂,h₃,h₄,mul_nonneg w.bp.le hχ.1,mul_le_mul_of_nonneg_left h₅ w.ep.le]
  · have h₁ : D.threshold*D.N ξ ≤ ceilingN D :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) D.threshold_pos.le
    have h₂ := (mul_le_of_le_one_right w.bp.le hχ.2).trans (hw.small.trans w.range.small)
    have h₃ := mul_le_mul_of_nonneg_right hs.2 hk.1
    have h₄ := mul_le_of_le_one_right (show 0 ≤ 3*(K+ceilingN D) by
      linarith only [h.nn,ceilingN_pos D]) hk.2
    unfold A span
    linarith only [h₁,h₂,h₃,h₄,mul_nonneg (mul_nonneg w.l_pos.le (D.pos ξ)) hk.1,
      h.nn,ceilingN_pos D]
  · rw [abs_mul,abs_of_pos w.ep]
    exact mul_le_of_le_one_right w.ep.le (slope_bound _)
  rw [Prod.snd_sub,hf,Pi.sub_apply,hy,hx,Prod.fst_sub,ha,Pi.sub_apply,Prod.snd_sub,hb,Pi.sub_apply]
  unfold A χ
  linarith only [congrArg (fun z : ℝ => (w.ε*(X t).2 ξ-w.l*D.N ξ)*z) he]

end Shot

end Datum.Well
end HeatSelection.Switch
