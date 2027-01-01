module

public import HeatProof.ShiftPulse

/-!
# A fixed finite window detecting any uniformly positive perturbation of the initial state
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
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}
    {S I : Set ℝ} {Y R f j u v : Path g} {p : Mode g}


namespace SlowTest
variable {θ M : ℝ} (m : D.SlowTest k)

theorem window (p : Mode g) (hk : k < 0) (hs : -θ < k) (ha : 0 ≤ a) (M : ℝ) :
    ∃ d c t : ℝ, 0 < d ∧ 0 < c ∧ a ≤ t ∧ ∀ᶠ b in atTop, a ≤ b ∧ t ≤ b ∧
      ∃ e : ℝ, 0 < e ∧ ∀ {Z : ℝ → E g} {f j : Path g},
        D.Defect (Icc 0 b) (firstPart Z) (lastPart Z) f j e →
        D.Defect (Icc a b) (firstPart Z-run k d 0 m.x) (lastPart Z-run k d 0 m.p)
          (f-run k d 0 m.f) (j-run k d 0 m.j) e →
        ones g ≤ (Z 0).1 → 0 ≤ (Z b).2+c • D.P → M*Real.exp (-θ*t) < ‖Z t‖ := by
  obtain ⟨d,hd,hh⟩ := m.two_steps p hk ha
  obtain ⟨q,hq,hq'⟩ := pulse_read (m := m) hd
  have ht : Tendsto (fun r : ℝ => -θ*r-k*r) atTop atBot := by
    simpa only [sub_mul,id] using
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hs))
  obtain ⟨t,h₁,h₂⟩ := ((eventually_ge_atTop a).and (slower ht (‖D.read‖*M) hq)).exists
  let c := (q*Real.exp (k*t)-‖D.read‖*M*Real.exp (-θ*t))/4
  have hc : 0 < c := by unfold c;linarith only [h₂]
  refine ⟨d,c,t,hd,hc,h₁,?_⟩
  filter_upwards [m.tail hk hd hc,eventually_ge_atTop t] with b hb ht
  obtain ⟨e,he,hi⟩ := hh b (h₁.trans ht)
  refine ⟨h₁.trans ht,ht,e,he,?_⟩
  intro Z f j hu hv hy hr
  have hg := hi hu hv hc.le hy hr hb t ⟨h₁,ht⟩
  have hx := hq' t (Z t + (2*c) • D.axisPair) hg
  rw [map_add,map_smul,read_axis,smul_eq_mul,mul_one] at hx
  by_contra! hn
  have hm := (le_abs_self (D.read (Z t))).trans ((D.read.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  unfold c at hx hc
  linarith only [hx,hc,hm]

end SlowTest

theorem slow_negative (D : Datum g) {θ : ℝ} (ht : 0 < θ) :
    ∃ k : ℝ, k < 0 ∧ -θ < k ∧ Nonempty (D.SlowTest k) := by
  have hh : ∀ᶠ k : ℝ in 𝓝[<] 0, -θ < k ∧ (k ≠ 0 → Nonempty (D.SlowTest k)) :=
    ((eventually_gt_nhds (neg_neg_of_pos ht)).and D.has_slow_test).filter_mono nhdsWithin_le_nhds
  obtain ⟨k,hn,hl,hk⟩ := (eventually_mem_nhdsWithin.and hh).exists
  have hn : k < 0 := hn
  exact ⟨k,hn,hl,hk hn.ne⟩

end Datum
end HeatSelection.Switch
