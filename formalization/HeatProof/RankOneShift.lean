module

public import HeatProof.ReferenceAxis

/-!
# A bounded rank-one regularization at the double limit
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


def marker : E g := (0,(‖D.Y‖^2)⁻¹ • D.Y)
def read : E g →L[ℝ] ℝ := -dual D.marker
def pin : Mat g := D.read.smulRight D.marker

theorem read_eq (X : E g) : D.read X = symp X D.marker := by
  rw [read,neg_apply,dual_apply,symp_skew X]

theorem read_axis : D.read D.axisPair = 1 := by
  rw [D.read_eq,symp,axisPair,marker]
  simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,inner_zero_right,sub_zero]
  exact inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr D.Y_ne))

theorem pin_eq (X : E g) : D.pin X = D.read X • D.marker := rfl

def augmented (V : Mat g) (s : ℝ) := V-s • 1+D.pin
def OK (V : Mat g) (s : ℝ) := IsUnit (1+G D.hg*D.augmented V s)
def resolvent (V : Mat g) (s : ℝ) := solve (G D.hg) (D.augmented V s)

theorem pin_graph : Graph (D.augmented V s) X Y ↔
    Graph V X (Y-D.read X • D.marker+s • X) := by
  rw [augmented,graph_add,graph_shift,D.pin_eq]

theorem ok_ref : D.OK D.ref 0 := by
  apply invert (compact D.hg)
  intro X hx
  have hh := D.pin_graph.mp ((graph_iff D.hg).mpr hx)
  rw [zero_smul,add_zero] at hh
  have he := D.ref_sym D.axis_graph hh
  rw [symp_sub,symp_zero,symp_smul,← D.read_eq,D.read_axis,mul_one,symp_zero,zero_sub,
    neg_eq_zero] at he
  rw [he,zero_smul,sub_zero] at hh
  obtain ⟨c,hc⟩ := reference_kernel hh
  rw [hc,map_smul,D.read_axis,smul_eq_mul,mul_one] at he
  rw [hc,he,zero_smul]

theorem cont_augmented : Continuous (fun p : Mat g × ℝ => D.augmented p.1 p.2) := by
  unfold augmented
  fun_prop

theorem open_ok : IsOpen {p : Mat g × ℝ | D.OK p.1 p.2} :=
  (invert_open (G D.hg)).preimage D.cont_augmented

theorem cont_resolvent {V : Mat g} {s : ℝ} (hu : D.OK V s) :
    ContinuousAt (fun p : Mat g × ℝ => D.resolvent p.1 p.2) (V,s) :=
  (inverse_cont (G := G D.hg) (V := D.augmented V s) hu).tendsto.comp
    (D.cont_augmented.tendsto (V,s))

variable {D}

theorem OK.solve (h : D.OK V s) :
    Graph V X (Y-D.read X • D.marker+s • X) ↔ X = D.resolvent V s Y :=
  D.pin_graph.symm.trans ((graph_iff D.hg).trans (solve_iff (G := G D.hg) (V := D.augmented V s) h X Y))

end Datum
end HeatSelection.Switch
