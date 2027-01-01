module

public import HeatProof.FormBarrier

/-!
# A one-sided estimate from either end of a fast trajectory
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


def FastOn (D : Datum g) (S : Set ℝ) (X : ℝ → E g) := ∀ t ∈ S, D.IsFast (X t)

def Growing (D : Datum g) (B : Form g) : Prop :=
  ∀ ⦃X Y : E g⦄, Graph D.ref X Y → D.IsFast X → 4*‖X‖^2 ≤ rateForm B X Y

theorem trace_gauge_bound (hg : Growing D B) (hb : ‖B‖ ≤ c)
    (hz : |z| * c ≤ 1) (hn : z ≠ 0)
    (h : Arc D.ref S X f) (ho : FastOn D S X) (hs : Icc s t ⊆ S) (ht : s ≤ t)
    (hf : ∀ r ∈ Icc s t, ‖f r‖^2 ≤ R^2*Real.exp (z*(r-l))) :
    traceGauge B z l (c^2*R^2) X s ≤ traceGauge B z l (c^2*R^2) X t := by
  have hc : ContinuousOn (fun r => B (X r) (X r)) S :=
    (B.continuous.comp_continuousOn h.cont).clm_apply h.cont
  apply ac_le_on _ ht
  · intro a b ha hl he
    obtain ⟨v,hv,hv'⟩ := h.strong D.hg hs ha hl he
    apply ac_le (trace_gauge_ac _ _ _ _ hv hl.le) hl.le
    filter_upwards [hv.hasDeriv hl.le,hv',dt_ae_closed a b] with r hr hx hi
    have hr' : r ∈ Icc s t := ⟨ha.le.trans hi.1,hi.2.trans he.le⟩
    apply trace_gauge_rate hr hn
    apply le_trans _ (trace_slope hb hz (hg hx (ho r (hs hr'))))
    rw [mul_assoc (c^2)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hf r hr') (sq_nonneg _)) _
  unfold traceGauge
  exact ((show Continuous (fun r => Real.exp ((-2*z)*(r-l))) by fun_prop).continuousOn.mul
    (hc.mono hs)).sub (show Continuous (fun r => c^2*R^2/z * Real.exp ((-z)*(r-l))) by
      fun_prop).continuousOn

theorem trace_right (hg : Growing D B) (hb : ‖B‖ ≤ c)
    (hz : z * c ≤ 1) (hn : 0 < z)
    (h : Arc D.ref S X f) (ho : FastOn D S X) (hs : Icc s t ⊆ S) (ht : s ≤ t)
    (hf : ∀ r ∈ Icc s t, ‖f r‖^2 ≤ R^2*Real.exp (z*(r-s))) :
    B (X s) (X s) ≤ Real.exp ((-2*z)*(t-s))*(c*‖X t‖^2) + c^2*R^2/z := by
  have hi := trace_gauge_bound hg hb (by rwa [abs_of_pos hn]) hn.ne' h ho hs ht hf
  simp only [traceGauge,sub_self,mul_zero,Real.exp_zero,one_mul,mul_one] at hi
  have hh := (le_abs_self _).trans ((form_quad B (X t)).trans
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))
  have hl := mul_le_mul_of_nonneg_left hh (Real.exp_pos ((-2*z)*(t-s))).le
  linarith only [hi,hl,show 0 ≤ c^2*R^2/z*Real.exp ((-z)*(t-s)) by positivity]

theorem trace_left (hg : Growing D B) (hb : ‖B‖ ≤ c)
    (hz : z * c ≤ 1) (hn : 0 < z)
    (h : Arc D.ref S X f) (ho : FastOn D S X) (hs : Icc s t ⊆ S) (ht : s ≤ t)
    (hf : ∀ r ∈ Icc s t, ‖f r‖^2 ≤ R^2*Real.exp ((-z)*(r-t))) :
    -B (X t) (X t) ≤ Real.exp ((-2*z)*(t-s))*(c*‖X s‖^2) + c^2*R^2/z := by
  have hi := trace_gauge_bound hg hb (z := -z) (by rwa [abs_neg,abs_of_pos hn])
    (neg_ne_zero.mpr hn.ne') h ho hs ht hf
  simp only [traceGauge,sub_self,mul_zero,Real.exp_zero,one_mul,mul_one,div_neg_eq_neg_div,
    neg_neg,show -2*(-z)*(s-t) = -2*z*(t-s) by ring] at hi
  have hh := (neg_le_abs _).trans ((form_quad B (X s)).trans
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))
  have hl := mul_le_mul_of_nonneg_left hh (Real.exp_pos ((-2*z)*(t-s))).le
  linarith only [hi,hl,show 0 ≤ c^2*R^2/z*Real.exp (z*(s-t)) by positivity]

end Spectral
end HeatSelection.Switch
