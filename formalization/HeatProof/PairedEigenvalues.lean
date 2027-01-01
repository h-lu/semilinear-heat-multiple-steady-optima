module

public import HeatProof.SmallRoot

/-!
# Eigenvector pairing and convergence of the positive root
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

namespace Datum
variable (D : Datum g) {X Y Z F : E g} {V : Mat g} {r s t : ℝ}

namespace Root
variable {D} (h : D.Root V r)


include h

theorem scalar : D.scalar V 0 = r^2*D.curvature V 0 r :=
  (sub_eq_zero.mp ((h.zero.evaluate h.plus h.sym).symm.trans h.vanish))

theorem vanish_neg : D.scalar V (-r) = 0 := (h.plus.even h.minus h.sym).trans h.vanish

theorem eigen_pos : Graph V (D.branch V r) (r • D.branch V r) := by
  simpa only [h.vanish,zero_smul,zero_add] using h.plus.branch_graph

theorem eigen_neg : Graph V (D.branch V (-r)) ((-r) • D.branch V (-r)) := by
  simpa only [h.vanish_neg,zero_smul,zero_add] using h.minus.branch_graph

theorem cross : 0 < symp (D.branch V (-r)) (D.branch V r) := by
  rw [h.minus.pair_divide h.plus,sub_neg_eq_add]
  exact mul_pos (add_pos h.pos h.pos) h.pair

theorem limit_bound : r ≤ Real.sqrt (D.scalar V 0 / (D.inertia/2)) := by
  apply Real.le_sqrt_of_sq_le
  rw [h.scalar,le_div_iff₀ (half_pos D.inertia_pos)]
  exact mul_le_mul_of_nonneg_left h.lower (sq_nonneg r)

omit h in
theorem tends {ι : Type} {l : Filter ι} {A : ι → Mat g} {u : ι → ℝ}
    (hu : ∀ᶠ i in l, D.Root (A i) (u i)) (hA : Tendsto A l (𝓝 D.ref)) :
    Tendsto u l (𝓝 0) := by
  have hs := ((D.scalar_cont.tendsto.comp hA).div_const (D.inertia/2)).sqrt
  simp only [D.scalar_ref,zero_div,Real.sqrt_zero,Function.comp_def] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (hu.mono fun _ h => h.pos.le) (hu.mono fun _ h => h.limit_bound)

end Root
end Datum
end HeatSelection.Switch
