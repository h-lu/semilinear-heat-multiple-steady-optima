module

public import HeatProof.SupportBarrier

/-!
# Recovering the leading coefficient of a continuous value from its time supports
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace UpperTouch
variable {f g : ℝ → ℝ} {s t T a b c k r v u : ℝ}


theorem asymptotic (hr : 0 < r) (hc : ContinuousOn f (Ici 0)) (hl : Tendsto f atTop (𝓝 u))
    (hh : ∀ η > 0, ∀ᶠ T in atTop, ∃ k, UpperTouch f T k ∧
      |k*Real.exp (r*T)+c| < η) :
    Tendsto (fun T => (f T-u)*Real.exp (r*T)) atTop (𝓝 (c/r)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hi : -r*(c/r) = -c := by rw [neg_mul,mul_div_cancel₀ _ hr.ne']
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hh _ (mul_pos hr (half_pos he)))
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (0:ℝ)] with T ha ht
  have hc' := hc.mono (Ici_subset_Ici.mpr ht)
  have h₁ : c/r-ε/2 ≤ (f T-u)*Real.exp (r*T) := by
    apply lower hr hc' hl
    intro t h
    obtain ⟨k,hk,hv⟩ := hA t (ha.trans h)
    exact ⟨k,hk,by linarith only [hi,(abs_lt.mp hv).2]⟩
  have h₂ : (f T-u)*Real.exp (r*T) ≤ c/r+ε/2 := by
    apply upper hr hc' hl
    intro t h
    obtain ⟨k,hk,hv⟩ := hA t (ha.trans h)
    exact ⟨k,hk,by linarith only [hi,(abs_lt.mp hv).1]⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h₁,h₂,he]

end UpperTouch
end HeatSelection
