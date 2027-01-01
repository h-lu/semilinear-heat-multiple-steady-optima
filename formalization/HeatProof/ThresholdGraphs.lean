module

public import HeatProof.ThresholdSlope

/-!
# The two uniform graphs with the prescribed Lipschitz and separation constants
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
open Prepared
namespace Oriented
variable {K₀ A B s t c r : ℝ} {u v : H g} {P : Settings D (enlarged K₀)}
    (o : P.Oriented A w)


def graphMin (P : Settings D (enlarged K₀)) := D.amplitude/2/P.anchorFactor

def graphMax (P : Settings D (enlarged K₀)) (A : ℝ) :=
  max (2*D.amplitude/change P A) (lip P/change P A)

theorem graphMin_pos (P : Settings D (enlarged K₀)) :
    0 < graphMin P := div_pos (half_pos D.amplitude_pos) P.anchor_pos

theorem graphMax_pos (P : Settings D (enlarged K₀)) (hk : 0 < K₀) (hA : 0 < A) :
    0 < graphMax P A :=
  lt_max_of_lt_right (div_pos (lip_pos P) (change_pos P hk hA))

theorem graph_lip (hk : 0 < K₀) (hu : u ∈ centered g K₀) (hv : v ∈ centered g K₀)
    (i : Bool) : |o.mark hk i u-o.mark hk i v| ≤ graphMax P A*‖u-v‖ := by
  obtain ⟨hs,he⟩ := o.mark_spec hk hu i
  obtain ⟨ht,hf⟩ := o.mark_spec hk hv i
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀' (change_pos P hk o.slope_pos)]
  have hl := o.slope_lower hk hv ht hs (hf.symm ▸ location_in w i)
  rw [hf,← he] at hl
  exact hl.trans (o.lateral hv hu hs |>.trans_eq (by rw [norm_sub_rev]))

theorem graph_bounds (hk : 0 < K₀) (hu : u ∈ centered g K₀) :
    graphMin P*w.ε ≤ o.mark hk false u-o.mark hk true u ∧
      o.mark hk false u-o.mark hk true u ≤ graphMax P A*w.ε := by
  obtain ⟨hs,he⟩ := o.mark_spec hk hu true
  obtain ⟨ht,hf⟩ := o.mark_spec hk hu false
  have hl := o.slope_lower hk hu hs ht (he.symm ▸ location_in w true)
  have hr := o.slope_upper hu hs ht
  have hp := sub_pos.mpr (o.ordered hk hu)
  have hy : |o.response u (o.mark hk false u)-o.response u (o.mark hk true u)| = w.d := by
    rw [he,hf]
    exact show |(0:ℝ)- -w.d| = w.d by rw [sub_neg_eq_add,zero_add,abs_of_pos w.d_pos]
  rw [hy,abs_of_pos hp] at hl hr
  constructor
  · rw [graphMin,div_mul_eq_mul_div,div_le_iff₀' P.anchor_pos]
    apply (o.low.trans hr).trans
    apply mul_le_mul_of_nonneg_right _ hp.le
    unfold anchorFactor
    linarith only [mul_nonneg (lip_pos P).le (norm_nonneg (ones g))]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) w.ep.le)
  rw [div_mul_eq_mul_div,le_div_iff₀' (change_pos P hk o.slope_pos)]
  exact hl.trans o.high

theorem graphs (hk : 0 < K₀) :
    Graphs K₀ w.ε (graphMin P) (graphMax P A) (o.mark hk true) (o.mark hk false) :=
  fun _ hu => ⟨o.ordered hk hu,(o.graph_bounds hk hu).1,(o.graph_bounds hk hu).2,
    fun _ hv => ⟨o.graph_lip hk hu hv true,o.graph_lip hk hu hv false⟩⟩

end Oriented

end Settings

end Datum
end HeatSelection.Switch
