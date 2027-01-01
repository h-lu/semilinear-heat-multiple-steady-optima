module

public import HeatProof.AnyPeriod

/-!
# A positive initial barrier forces a positive cost on a fixed window
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Well
variable {D : Datum g} (w : D.Well)


theorem initial {x : H g} {Y : ℕ → Path g} {y : Path g}
    (hy : ContinuousOn y (Icc 0 1)) (he : y 0 = x)
    (hl : TendstoUniformlyOn Y y atTop (Icc 0 1)) (hx : 0 < w.barrier x) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ᶠ n in atTop, ∀ r ∈ Icc 0 t,
      w.barrier x/2 ≤ w.barrier (Y n r) := by
  obtain ⟨η,hη,hh⟩ := Metric.continuousAt_iff.mp (w.barrier_cont.continuousAt (x := x))
    (w.barrier x/2) (half_pos hx)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousOn_iff.mp hy 0 (left_mem_Icc.mpr zero_le_one)
    (η/2) (half_pos hη)
  let t := min (δ/2) 1
  have ht : t ≤ 1 := min_le_right _ _
  refine ⟨t,lt_min (half_pos hδ) one_pos,ht,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl _ (half_pos hη)] with n h
  intro r hr
  have h₁ := Icc_subset_Icc le_rfl ht hr
  have h₂ := hd r h₁ (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hr.1]
    exact (hr.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  rw [he] at h₂
  have hi := hh (x := Y n r) (by
    have h₃ := h r h₁
    linarith only [h₂,h₃,dist_comm (y r) (Y n r),dist_triangle (Y n r) (y r) x])
  rw [Real.dist_eq,abs_lt] at hi
  linarith only [hi.1]

end Datum.Well
end HeatSelection.Switch
