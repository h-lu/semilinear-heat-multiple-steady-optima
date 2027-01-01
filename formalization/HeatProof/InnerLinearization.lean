module

public import HeatProof.SampleRigidity

/-!
# Sharper Lipschitz estimates near the origin inside a fixed central patch
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

variable {τ L U K T M R : ℝ} {X Y : ℝ → E g} {z : ℝ → Spectral.Phase}

variable {θ A B : ℝ}


theorem inner_lip {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ a) {Z W : E g}
    (hz : PairBound Z c) (hw : PairBound W c) :
    ‖h.planeLift.field Z-h.planeLift.field W‖ ≤ w.params.L c*‖Z-W‖ := by
  rw [h.fit.toValid.agree (hz.mono hu),h.fit.toValid.agree (hw.mono hu),
    ← w.params.local_eq hc hz.1 (hz.2.mono (hu.trans h.fit.unit)),
    ← w.params.local_eq hc hw.1 (hw.2.mono (hu.trans h.fit.unit))]
  exact w.params.state.pair_lip (w.params.costate hc) _ _

theorem inner_error {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ a)
    (hx : PairBound (h.restore x) c) (hy : PairBound (h.restore y) c) :
    ‖h.dynamics x-h.dynamics y-nilpotent (x-y)‖ ≤ perturbation d δ c w*‖x-y‖ := by
  have he := w.unchart_size h.first h.second
    (w.chart (h.dynamics x-h.dynamics y-nilpotent (x-y)))
  rw [w.unchart_chart h.head,map_sub w.chart,map_sub w.chart,h.forward,h.forward] at he
  have h₁ := h.inner_lip hc hu hx hy
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (h.restore_lip x y) (w.params.L_nn hc))
  have h₃ := ((coords D).le_opNorm _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  apply he.trans
  have h₄ : h.planeLift.reduced (w.chart x)-h.planeLift.reduced (w.chart y) -
      w.chart (nilpotent (x-y)) =
      nilpotent (w.chart (x-y))-w.chart (nilpotent (x-y))+
        coords D (h.planeLift.field (h.restore x)-h.planeLift.field (h.restore y)) := by
    simp only [Sheet.reduced,map_sub,restore]
    abel
  rw [h₄]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (shear w (x-y)) h₃)) (by norm_num : (0:ℝ) ≤ 3)).trans
  unfold perturbation
  exact le_of_eq (by ring)

theorem inner_bound {c : ℝ} (hx : widthFactor b d δ*‖x‖ ≤ c) :
    PairBound (h.restore x) c := by
  have hn := Sheet.Jet.smooth_nn (P := h.planeLift)
  apply (h.planeLift.lift_size (w.chart x)).mono
  apply (mul_le_mul_of_nonneg_left (w.chart_size h.length x) hn).trans
  unfold widthFactor at hx
  rw [abs_of_nonneg hn] at hx
  linarith only [hx,norm_nonneg x,mul_nonneg b.extent_pos.le (norm_nonneg x)]

theorem inner_lim (m : Margin b) (d : Decay D) (δ : ℝ) (ha : 0 < a) {η : ℝ} (he : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ForSmall (D := D) (fun w => ∀ h : Patch m w d a δ,
      ∀ ⦃x y : Spectral.Phase⦄, ‖x‖ ≤ R → ‖y‖ ≤ R →
        ‖h.dynamics x-h.dynamics y-nilpotent (x-y)‖ ≤ η*‖x-y‖) := by
  obtain ⟨c,⟨hc,hu⟩,e,hε,hh⟩ := ((eventually_mem_set.mpr
    (Ioc_mem_nhdsGT ha)).and (nest.mp ((perturbation_lim d δ).eventually_le_const he))).exists
  have hp : 0 < widthFactor b d δ := by linarith only [width_large b d δ]
  refine ⟨c/widthFactor b d δ,div_pos hc hp,e,hε,?_⟩
  intro w hw h x y hx hy
  exact (h.inner_error hc.le hu (h.inner_bound ((le_div_iff₀' hp).mp hx))
    (h.inner_bound ((le_div_iff₀' hp).mp hy))).trans
      (mul_le_mul_of_nonneg_right (hh w hw) (norm_nonneg _))

end Datum.Bounds.Patch
end HeatSelection.Switch
