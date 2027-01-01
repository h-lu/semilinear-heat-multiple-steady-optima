module

public import HeatProof.HamiltonSupport

/-!
# Reading a supporting slope from a good time in the middle third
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


variable {w} {M : ℝ} (i : SpeedBudget w.model T x u y p R M)
include i

theorem good_time (ht : 3 ≤ T) : ∃ s ∈ Icc (T/3) (2*T/3), ∃ W : E g,
    w.params.Dynamics (w.optPath y p s) W ∧ ‖W‖ ≤ Real.sqrt (3*M+1) ∧
      UpperTouch (w.excess x) T (-w.params.hamilton (w.optPath y p s) W) := by
  obtain ⟨ha,hs,hi,hl⟩ := middle_third ht
  obtain ⟨v,q,l,hv,hq,hb⟩ := i.budget
  obtain ⟨V,hV,he⟩ := (opt_motion i.toSystem).ref.strong D.hg Subset.rfl hs hi hl
  have hh : ∀ᵐ r ∂dt (T/3) (2*T/3), w.params.Dynamics (w.optPath y p r) (v r,-q r) ∧
      UpperTouch (w.excess x) T (-w.params.hamilton (w.optPath y p r) (v r,-q r)) := by
    have hm := dt_mono hs.le hl.le
    filter_upwards [he,hV.hasDeriv hi.le,ae_mono (dt_mono ha hl.le)
      (hv.primitive.hasDeriv (ha.trans (hi.le.trans hl.le))),
      ae_mono hm (hq.derivatives.primitive.hasDeriv i.state.1),ae_mono hm i.input,
      ae_mono hm (cost_derivative w.model i.state),dt_ae_closed (T/3) (2*T/3)]
      with r hd h₁ h₂ h₃ hu hc hr
    have hj : HasDerivAt (w.optPath y p) (v r,-q r) r :=
      h₂.prodMk (h₃.const_sub w.terminal)
    have hk : w.params.Dynamics (w.optPath y p r) (v r,-q r) := by
      rw [hj.unique h₁]
      exact hd
    exact ⟨hk,support_at i ⟨hs.trans_le hr.1,hr.2.trans_lt hl⟩ hk h₂ hc hu⟩
  obtain ⟨s,hs,⟨hd,hk⟩,hv,hq⟩ := bounded_middle ht hv.mem hq.derivatives.1 hb hh
  exact ⟨s,hs,_,hd,max_le hv (by rw [norm_neg];exact hq),hk⟩

end Datum.Well
end HeatSelection.Switch
