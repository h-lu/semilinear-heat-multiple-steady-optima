module

public import HeatProof.ArmProjection

/-!
# Normalized differences on a translated one-sided interval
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
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {d : Decay D}
    {a δ τ θ K L M s t r q v R : ℝ} {p : Mode g}


/-- Both members use one fixed well and one localized flow. The positive scalar
rescales the physical and planar differences together. -/
structure Sample {D : Datum g} {b : Bounds D} (m : Margin b)
    (d : Decay D) (a δ τ θ : ℝ) where
  w : D.Well
  h : Patch m w d a δ
  X : ℝ → E g
  Y : ℝ → E g
  x : Spectral.Phase
  y : Spectral.Phase
  s : ℝ
  R : ℝ
  pair : h.Together τ θ s X Y x y R
  z : ℝ
  pos : 0 < z
  first : z*‖X 0-Y 0‖ ≤ 1
  second : z*‖x-y‖ ≤ 1
  far : z*R ≤ 1

namespace Sample
variable (u : Sample m d a δ τ θ)

def J (t : ℝ) := u.z • (u.X t-u.Y t)
def Z (t : ℝ) := u.z • (u.h.flight u.x t-u.h.flight u.y t)
def trace (t : ℝ) := u.z • (u.h.shadow u.x t-u.h.shadow u.y t)

theorem J_norm (t : ℝ) : ‖u.J t‖ = u.z*‖u.X t-u.Y t‖ := norm_smul_of_nonneg u.pos.le _
theorem Z_norm (t : ℝ) : ‖u.Z t‖ = u.z*‖u.h.flight u.x t-u.h.flight u.y t‖ :=
  norm_smul_of_nonneg u.pos.le _
theorem Z_zero : u.Z 0 = u.z • (u.x-u.y) := by simp [Z]
theorem J0 : ‖u.J 0‖ ≤ 1 := (u.J_norm _).trans_le u.first
theorem Z0 : ‖u.Z 0‖ ≤ 1 := by rw [u.Z_norm,flight_zero,flight_zero];exact u.second

theorem estimate (ht : t ∈ uIcc 0 u.s) :
    ‖u.J t-u.trace t‖ ≤ armFactor b d δ a τ θ * Real.exp (-θ*|t|) := by
  have hh := u.pair.estimate ((le_inv_mul_iff₀ u.pos).mpr u.first)
    ((le_inv_mul_iff₀ u.pos).mpr u.second) ((le_inv_mul_iff₀ u.pos).mpr u.far) ht
  rw [J,trace,← smul_sub,norm_smul_of_nonneg u.pos.le]
  apply (mul_le_mul_of_nonneg_left hh u.pos.le).trans
  exact le_of_eq (by have := u.pos;field_simp)

theorem upper (ht : t ∈ uIcc 0 u.s) :
    ‖u.J t‖ ≤ armFactor b d δ a τ θ * Real.exp (-θ*|t|) + 6*d.coeff δ*‖u.Z t‖ := by
  apply (norm_le_norm_sub_add _ (u.trace t)).trans
  refine add_le_add (u.estimate ht) ?_
  rw [trace,norm_smul_of_nonneg u.pos.le,Z_norm,mul_left_comm (6*d.coeff δ)]
  exact mul_le_mul_of_nonneg_left (u.h.restore_lip _ _) u.pos.le

theorem recover (ht : t ∈ uIcc 0 u.s) :
    ‖u.Z 0‖ ≤ returnFactor d δ*Real.exp (δ*|t|)*‖u.J t‖ +
      returnFactor d δ*armFactor b d δ a τ θ*Real.exp (-(θ-δ)*|t|) := by
  have hh := u.pair.reverse ((le_inv_mul_iff₀ u.pos).mpr u.first)
    ((le_inv_mul_iff₀ u.pos).mpr u.second) ((le_inv_mul_iff₀ u.pos).mpr u.far) ht
  rw [Z_zero,norm_smul_of_nonneg u.pos.le,J_norm]
  apply (mul_le_mul_of_nonneg_left hh u.pos.le).trans
  exact le_of_eq (by have := u.pos;field_simp)

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
