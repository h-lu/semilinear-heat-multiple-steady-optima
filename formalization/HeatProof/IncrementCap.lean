module

public import HeatProof.IncrementMotion

/-!
# Spatial bounds for both the unscaled adjoint and the scaled difference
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
variable {D : Datum g} {w : D.Well} {K T z M C s t r k e a b c d : ℝ}
    {X Y : ℝ → E g} {S : Set ℝ} {p : Mode g}


open Bounds

def earlyCap (D : Datum g) (p : Mode g) (K : ℝ) :=
  let M := envelope D K+surge D p 0
  smoothSize g M ((D.reference.radius+1)*M)

theorem envelope_nn (D : Datum g) (p : Mode g) (hK : 0 ≤ K) :
    0 ≤ envelope D K + surge D p 0 := by
  have := ceilingN_pos D
  have := D.threshold_pos
  unfold envelope surge
  positivity

theorem earlyCap_nn (D : Datum g) (p : Mode g) (hK : 0 ≤ K) : 0 ≤ earlyCap D p K := by
  have := envelope_nn D p hK
  have := D.reference.radius_pos
  have := nashFactor_pos g
  unfold earlyCap smoothSize
  positivity

theorem Shot.early (i : w.Shot K T X) (hw : w.Slim)
    (hr : w.params.radius ≤ D.reference.radius+1)
    (ht : 0 ≤ t) (hl : t+1 ≤ T-p.lag w) :
    BoundedBy (X t).2 (earlyCap D p K) := by
  have hi : Icc t (t+1) ⊆ Icc 0 T := Icc_subset_Icc ht (hl.trans (sub_le_self _ (p.lag_nn w)))
  have hx (r) (hr : r ∈ Icc t (t+1)) : ‖X r‖ ≤ envelope D K+surge D p 0 :=
    (i.bound hw p (hi hr)).trans (add_le_add le_rfl (surge_mono D p
      (by linarith only [hr.2,hl])))
  have hp := D.reference.radius_pos
  have hm := envelope_nn D p i.nn
  apply back_cap i.motion.arc D.hg hi (by positivity)
    (hx _ (right_mem_Icc.mpr (le_add_of_nonneg_right zero_le_one)))
  intro r hh
  rw [total,zero_apply,zero_add,Function.comp_apply]
  exact (w.params.rhs_bound _).trans
    (mul_le_mul hr (hx _ hh) (norm_nonneg _) (by positivity))

theorem Variation_size_nn (D : Datum g) (hK : 0 ≤ K) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    0 ≤ Variation.spatialSize D K C M := by
  have := Variation.coefficient_pos D hK
  have := nashFactor_pos g
  unfold Variation.spatialSize smoothSize
  positivity

namespace Increment
variable (i : w.Increment K T X Y)
include i

theorem uniform (ht : b+1 ≤ T) (hM : 0 ≤ M)
    (hm : ∀ r ∈ Icc 0 (b+1), ‖deltaPath z X Y r‖ ≤ M)
    (hc : 0 ≤ C) (hx : BoundedBy (deltaPath z X Y 0).1 C) (hs : s ∈ Icc 0 b) :
    PairBound (deltaPath z X Y s) (Variation.spatialSize D K C M) :=
  (i.variation z).spatial i.left.nn (Icc_subset_Icc_right ht) hM hm hc hx hs

theorem interior (ht : b+2 ≤ T) (hb : 1 ≤ b) (hM : 0 ≤ M)
    (hm : ∀ r ∈ Icc (b-1) (b+2), ‖deltaPath z X Y r‖ ≤ M) (hs : s ∈ Icc b (b+1)) :
    PairBound (deltaPath z X Y s) (smoothSize g M (Variation.coefficient D K*M)) := by
  have hi : Icc (s-1) (s+1) ⊆ Icc (b-1) (b+2) :=
    Icc_subset_Icc (by linarith only [hs.1]) (by linarith only [hs.2])
  exact (i.variation z).interior i.left.nn (hi.trans (Icc_subset_Icc (sub_nonneg.mpr hb) ht))
    hM (fun r hr => hm _ (hi hr))

end Increment

end Datum.Well
end HeatSelection.Switch
