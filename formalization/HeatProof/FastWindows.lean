module

public import HeatProof.ExhaustionBound

/-!
# Uniform growth control as the periodic interval expands
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}

namespace Decay
variable (d : Decay D) {δ M K : ℝ}


theorem whole (hδ : 0 ≤ δ) (hz : δ ≤ d.k)
    (h : Arc D.ref univ X f) (ho : FastOn D univ X) (hx : Growth δ X)
    (hf : ExpBound δ R f) : ExpBound δ (d.C*R) X := by
  obtain ⟨M,hM,hm⟩ := hx
  intro r
  have ht := (d.vanish M δ |r|).add (tendsto_const_nhds (x := d.C*(R*Real.exp (δ*|r|))))
  rw [zero_add,← mul_assoc] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop |r|] with l hl
  have hl' := (abs_nonneg _).trans hl
  rw [mul_assoc d.C R,← mul_add]
  exact d.symmetric (h.mono (subset_univ _)) (ho.mono (subset_univ _)) hM hδ hz
    (hm.within hδ (by rw [abs_neg,abs_of_nonneg hl'])) (hm.within hδ (abs_of_nonneg hl').le) hf hl

theorem unique (hδ : 0 ≤ δ) (hz : δ ≤ d.k)
    (h : Arc D.ref univ X f) (ho : FastOn D univ X) (hx : Growth δ X)
    (k : Arc D.ref univ Y f) (hp : FastOn D univ Y) (hy : Growth δ Y) : X = Y := by
  have hh := h.sub k
  rw [sub_self] at hh
  have he := d.whole hδ hz hh (ho.sub hp) (hx.sub hy)
    (show ExpBound δ 0 (0 : ℝ → E g) from by intro; simp)
  funext t
  simpa [sub_eq_zero] using he t

theorem finite_window (hδ : 0 ≤ δ) (hz : δ ≤ d.k) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃f R⦄, Continuous f → FastOn D univ f → ExpBound δ R f →
      ∀ l : ℝ, 0 < l → ∃ X, Arc D.ref (Icc (-l) l) X f ∧ FastOn D (Icc (-l) l) X ∧
        ∀ r, |r| ≤ l → ‖X r‖ ≤ K*R*Real.exp (δ*|r|) := by
  obtain ⟨M,hM,hm⟩ := trace_control D
  have hp := d.cpos
  refine ⟨d.C*(2*M+1),by positivity,?_⟩
  intro f R hc hf hr l hl
  have h₀ := hr.nonneg
  let F := fun r => f (-l+r)
  have ho : FastOn D (Icc 0 (2*l)) F := fun r _ => hf _ trivial
  have ht := mul_pos two_pos hl
  obtain ⟨Y,hy,hy'⟩ := fast_periodic ht (show ContinuousOn F _ by unfold F; fun_prop) ho
  have he := hm ht hy hy' (R := R*Real.exp (δ*l)) (by positivity) (by
    intro r hh
    exact hr.within hδ (abs_le.mpr ⟨by linarith only [hh.1],by linarith only [hh.2]⟩))
  have hi : Icc (-l) l ⊆ (fun r => l+r) ⁻¹' Icc 0 (2*l) :=
    fun r hh => ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  let X := fun r => Y (l+r)
  have hx : Arc D.ref (Icc (-l) l) X f :=
    ((hy.1.shift l).mono hi).congr (fun _ _ => rfl)
      (by intro r _;simp [F])
  have hx' : FastOn D (Icc (-l) l) X := fun r hh => hy' _ (hi hh)
  refine ⟨X,hx,hx',?_⟩
  intro r hh
  have ha : ‖X (-l)‖ ≤ M*R*Real.exp (δ*l) := by simpa only [X,add_neg_cancel,mul_assoc] using he
  have hb : ‖X l‖ ≤ M*R*Real.exp (δ*l) := by simpa only [X,← two_mul,hy.2,mul_assoc] using he
  have hu := d.symmetric hx hx' (mul_nonneg hM.le h₀) hδ hz ha hb hr hh
  have hs := mul_le_of_le_one_right (show 0 ≤ M*R*Real.exp (δ*|r|) by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.pos.le)
      (sub_nonneg.mpr hh)))
  linarith only [hu,mul_le_mul_of_nonneg_left hs d.cpos.le]

end Decay

end Spectral
end HeatSelection.Switch
