module

public import HeatProof.PairedEigenvalues

/-!
# Rank-one poles at the two real roots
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


variable {D} {P : Problem g} {a p : H g} {J : Linearized P a p}

theorem OK.pole (hu : D.OK (frame D.hg J) r)
    (he : Graph (frame D.hg J) (D.branch (frame D.hg J) r) (r • D.branch (frame D.hg J) r))
    (hf : Graph (frame D.hg J) F ((-r) • F))
    (hc : symp F (D.branch (frame D.hg J) r) ≠ 0) :
    SimplePole P a p (r : ℂ) := by
  let E := D.branch (frame D.hg J) r
  let φ := (symp F E)⁻¹ • dual F
  have hp : φ E = 1 := by
    change (symp F E)⁻¹ * symp F E = 1
    exact inv_mul_cancel₀ hc
  apply simplePole D.hg J he hp
  · intro X h
    have hh : X = D.read X • E := hu.kernel h
    have hφ := congrArg φ hh
    rw [map_smul,hp,smul_eq_mul,mul_one] at hφ
    rw [hφ]
    exact hh
  intro X Y h
  have hh := frame_sym D.hg J hf h
  rw [symp_smul,symp_skew X F,neg_mul_neg] at hh
  change (symp F E)⁻¹ * symp F Y = r * ((symp F E)⁻¹ * symp F X)
  rw [hh,mul_left_comm]

theorem Root.poles (h : D.Root (frame D.hg J) r) :
    SimplePole P a p (r : ℂ) ∧ SimplePole P a p (-(r : ℂ)) := by
  refine ⟨h.plus.pole h.eigen_pos h.eigen_neg h.cross.ne',?_⟩
  rw [← Complex.ofReal_neg]
  apply h.minus.pole h.eigen_neg (F := D.branch (frame D.hg J) r)
  · rw [neg_neg]; exact h.eigen_pos
  rw [symp_skew]
  exact neg_ne_zero.mpr h.cross.ne'

end Datum
end HeatSelection.Switch
