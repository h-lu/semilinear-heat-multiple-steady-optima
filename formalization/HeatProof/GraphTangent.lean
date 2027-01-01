module

public import HeatProof.SheetJacobian

/-!
# The bounded linear variation of the full-line solution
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

namespace Sheet
variable {d : Decay D} {δ L : ℝ} (P : Sheet d δ L) {x y : Phase}

namespace Jet
variable {P} {A : ℝ} (j : Jet P A) {u v : Phase}


theorem Growth_smul (hx : Growth δ X) (a : ℝ) : Growth δ (a • X) := by
  obtain ⟨M,hM,hm⟩ := hx
  refine ⟨‖a‖*M,by positivity,?_⟩
  intro t
  rw [Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm t) (norm_nonneg a)

theorem plus (x u v : Phase) :
    j.variation x (u+v) = j.variation x u+j.variation x v := by
  have h := j.linearized x u
  have k := j.linearized x v
  apply j.determined (j.linearized _ _)
  refine ⟨?_,h.growth.add k.growth,?_⟩
  · exact (h.arc.add k.arc).congr (fun _ _ => rfl) (by
      intro t _
      simp only [source,Pi.add_apply,map_add])
  rw [Pi.add_apply,map_add,h.coord,k.coord]

theorem times (x u : Phase) (r : ℝ) :
    j.variation x (r • u) = r • j.variation x u := by
  have h := j.linearized x u
  apply j.determined (j.linearized _ _)
  refine ⟨?_,Growth_smul h.growth r,?_⟩
  · exact (h.arc.smul r).congr (fun _ _ => rfl) (by
      intro t _
      simp only [source,Pi.smul_apply,map_smul])
  rw [Pi.smul_apply,map_smul,h.coord]

def tangent (x : Phase) : Phase →L[ℝ] E g :=
  LinearMap.mkContinuous (f := {
    toFun u := j.variation x u 0
    map_add' u v := congrFun (j.plus x u v) 0
    map_smul' r u := congrFun (j.times x u r) 0
  }) (2*d.coeff δ) (fun u => (j.estimate x u).at_zero)

theorem tangent_eq (x u : Phase) : j.tangent x u = j.variation x u 0 := rfl

theorem tangent_bound (x : Phase) : ‖j.tangent x‖ ≤ 2*d.coeff δ :=
  (j.tangent x).opNorm_le_bound (mul_nonneg two_pos.le (zero_le_one.trans (d.coeff_large P.pos)))
    (fun u => (j.estimate x u).at_zero)

@[simp] theorem tangent_project (x u : Phase) : coords D (j.tangent x u) = u :=
  (j.linearized x u).coord

theorem tangent_fast (x u : Phase) :
    ‖D.fast (j.tangent x u)‖ ≤ slopeFactor d δ * L * ‖u‖ := by
  have h := j.linearized x u
  have he : ExpBound δ (L*(2*d.coeff δ*‖u‖)) (j.source x (j.variation x u)) := by
    intro t
    rw [mul_assoc L]
    exact (j.apply_bound _ _).trans (mul_le_mul_of_nonneg_left (j.estimate x u t) P.nonneg)
  apply (d.projected P.pos.le P.rate h.arc h.growth he).at_zero.trans
  unfold slopeFactor
  exact le_of_eq (by ring)

end Jet

end Sheet

end Spectral
end HeatSelection.Switch
