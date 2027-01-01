module

public import HeatProof.PotentialDerivative

/-!
# Two-state estimates for the restricted Hamiltonian
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral Local
namespace Datum.Params
variable {D : Datum g} (p : Params D) {a δ : ℝ} {d : Decay D} {X Y : E g}


variable {p} {V W : E g}

namespace Valid
variable (h : p.Valid d a δ)
include h

theorem trapezoid (hx : PairBound X a) (hy : PairBound Y a)
    (hu : p.Dynamics X W) (hv : p.Dynamics Y V) :
    |p.hamilton Y V-p.hamilton X W-symp (W+V) (Y-X)/2| ≤ 3*p.L a*‖Y-X‖^2 := by
  have he : |symp (p.force Y-p.force X) (Y-X)| ≤ 2*p.L a*‖Y-X‖^2 := by
    rw [← h.agree hx,← h.agree hy]
    apply (symp_norm _ _).trans
    rw [sq,mul_assoc 2,mul_assoc 2,← mul_assoc (p.L a)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.sheet.lip Y X)
      (norm_nonneg _)) two_pos.le
  have hj := abs_le.mp he
  have hk := abs_le.mp (h.potential_error hx hy)
  rw [hu.diff hv,add_symp,sub_symp (V-p.force Y),sub_symp,sub_symp]
  rw [sub_symp] at hj
  rw [abs_le]
  constructor <;> linarith only [hj,hk]

theorem first_order (hx : PairBound X a) (hy : PairBound Y a)
    (hu : p.Dynamics X W) (hv : p.Dynamics Y V) :
    |p.hamilton Y V-p.hamilton X W-symp W (Y-X)| ≤
      (3*p.L a*‖Y-X‖+‖V-W‖)*‖Y-X‖ := by
  have hh := abs_le.mp (h.trapezoid hx hy hu hv)
  have he := abs_le.mp (symp_norm (V-W) (Y-X))
  rw [add_symp] at hh
  rw [sub_symp] at he
  rw [abs_le]
  constructor <;> linarith only [hh,he]

end Valid

theorem symp_diff (X Y V W : E g) :
    |symp V Y-symp W X| ≤ 2*‖V-W‖*‖Y‖+2*‖W‖*‖Y-X‖ := by
  rw [show symp V Y-symp W X = symp (V-W) Y+symp W (Y-X) by
    rw [sub_symp,symp_sub];ring]
  exact (abs_add_le _ _).trans (add_le_add (symp_norm _ _) (symp_norm _ _))

def Valid.energy (h : p.Valid d a δ) (x : Spectral.Phase) :=
  p.hamilton (h.sheet.lift x) (h.jet.vector x)

theorem Valid.energy_zero (h : p.Valid d a δ) : h.energy 0 = 0 := by
  have hy : Shape (0 : H g) = 0 := shape_lip.compLp_zero _
  simp [energy,hamilton,psi,hy]

end Datum.Params
end HeatSelection.Switch
