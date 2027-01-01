module

public import HeatProof.CutOrientation

/-!
# Comparisons of optimal paths on the overlap of two central intervals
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


def span (w : D.Well) (T : ℝ) := (P.finish w T-P.L)/2

def overlap (w : D.Well) (T U : ℝ) := min (P.span w T) (P.span w U)

def remote (s : ℝ) := farScale P.τ P.θ s (2*tracker P.b P.d P.δ P.a P.τ)

theorem remote_lim : Tendsto P.remote atTop (𝓝 0) := by
  have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop P.separated)
  have he := hh.const_mul (2*tracker P.b P.d P.δ P.a P.τ)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [remote,farScale,abs_of_nonneg ht,Function.comp_apply,id,neg_mul]

theorem span_lim (w : D.Well) : Tendsto (P.span w) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [P.long w (2*s)] with t ht
  unfold span
  linarith only [ht]

theorem overlap_lim (w : D.Well) {F G : ℕ → ℝ} (hf : Tendsto F atTop atTop)
    (hg : Tendsto G atTop atTop) :
    Tendsto (fun n => P.overlap w (F n) (G n)) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [((P.span_lim w).comp hf).eventually (eventually_ge_atTop s),
    ((P.span_lim w).comp hg).eventually (eventually_ge_atTop s)] with n hn hm
  exact le_min hn hm

namespace Prepared
variable {P} {h : P.Prepared w}

namespace Frame
variable (i : h.Frame T X)
include i

theorem span_nn : 0 ≤ P.span w T := div_nonneg (sub_nonneg.mpr i.strip.ordered) two_pos.le

theorem overlap_nn (j : h.Frame U Y) : 0 ≤ P.overlap w T U :=
  le_min i.span_nn j.span_nn

theorem near (ht : s ≤ P.span w T) : P.L+s ≤ T := by
  unfold span at ht
  exact le_trans (by linarith only [i.strip.ordered,ht] : P.L+s ≤ P.finish w T) P.before

theorem far (ht : s ≤ P.span w T) : 0 ≤ P.finish w T + -s := by
  unfold span at ht
  linarith only [i.strip.ordered,ht,P.lpos]

theorem entry (j : h.Frame U Y) (hs : 0 ≤ s) (ht : s ≤ P.overlap w T U) :
    h.h.Entry K P.L P.τ P.θ s (P.remote s) X Y (h.left T X) (h.left U Y) := by
  obtain ⟨hc,hd⟩ := le_min_iff.mp ht
  refine h.h.entry_of_shots i.best.toShot j.best.toShot h.slim P.lpos.le hs
    (i.near hc) (j.near hd) ?_
  change s ≤ (_-_)/2 at hc hd
  exact (i.strip.left hs (by linarith only [hc])).together
    (j.strip.left hs (by linarith only [hd])) h.rates

theorem exit (j : h.Frame U Y) (hs : 0 ≤ s) (ht : s ≤ P.overlap w T U) :
    h.h.EndPair P.p K P.L P.τ P.θ (-s) (P.remote s)
      (fun t => X (P.finish w T+t)) (fun t => Y (P.finish w U+t)) (h.right T X) (h.right U Y) := by
  obtain ⟨hc,hd⟩ := le_min_iff.mp ht
  refine h.h.end_of_shots P.p i.best.toShot j.best.toShot h.slim
    (i.far hc) (j.far hd) ?_
  change s ≤ (_-_)/2 at hc hd
  rw [show P.remote s=P.remote (-s) by simp only [remote,farScale,abs_neg]]
  exact (i.strip.right hs (by linarith only [hc])).together
    (j.strip.right hs (by linarith only [hd])) h.rates

end Frame

end Prepared

end Settings

end Datum
end HeatSelection.Switch
