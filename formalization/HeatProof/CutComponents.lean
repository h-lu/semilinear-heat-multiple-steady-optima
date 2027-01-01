module

public import HeatProof.CappedGradient

/-!
# Component estimates for the localized vector field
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

namespace Local
variable {a b c x y r L K A M : ℝ}

variable {u v h k : H g} {X Y Z : E g} {R B : ℝ}


theorem prod_error (hb : PairBound (X-Y) R) (hR : 0 ≤ R) :
    ‖prodTerm X-prodTerm Y-prodGrad Y (X-Y)‖ ≤ 9*R*‖X-Y‖ := by
  let Δ := capped.field X.2-capped.field Y.2
  let B := tangent.field X.1-tangent.field Y.1-tangent.op Y.1 (X.1-Y.1)
  have he : prodTerm X-prodTerm Y-prodGrad Y (X-Y) =
      capOp Y.2 B+multSlope Y.1 (Δ-capped.op Y.2 (X.2-Y.2))+
        (multSlope X.1 Δ-multSlope Y.1 Δ) := by
    simp only [prodTerm,grad_eq,B,Δ,map_sub]
    rw [← exchange,← exchange]
    abel
  have h₁ := (cap_size Y.2 _).trans (mul_le_mul_of_nonneg_left
    (tangent.error (u := X.1) (v := Y.1) hb.1) two_pos.le)
  have h₂ := (multSlope_norm Y.1 _).trans (capped.error (u := X.2) (v := Y.2) hb.2)
  have h₃ := (slope_change (v := X.1) (u := Y.1) hb.1 Δ).trans
    (mul_le_mul_of_nonneg_left (capped.lipschitz X.2 Y.2) hR)
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans
  have ha : ‖X.1-Y.1‖ ≤ ‖X-Y‖ := fst_le (X-Y)
  have hc : ‖X.2-Y.2‖ ≤ ‖X-Y‖ := snd_le (X-Y)
  linarith only [mul_le_mul_of_nonneg_left ha hR,mul_le_mul_of_nonneg_left hc hR,
    mul_nonneg hR (norm_nonneg (X-Y))]

structure Component (g : Geometry) (L K : ℝ) where
  field : E g → H g
  grad : E g → Row g
  pos : 0 ≤ L
  second : 0 ≤ K
  zero : field 0 = 0
  lip : ∀ x y, ‖field x-field y‖ ≤ L*‖x-y‖
  size : ∀ x z, ‖grad x z‖ ≤ L*‖z‖
  change : ∀ ⦃x y R⦄, PairBound (x-y) R → 0 ≤ R → ∀ z, ‖grad x z-grad y z‖ ≤ K*R*‖z‖
  remain : ∀ ⦃x y R⦄, PairBound (x-y) R → 0 ≤ R →
    ‖field x-field y-grad y (x-y)‖ ≤ K*R*‖x-y‖

def product (g : Geometry) : Component g 3 9 :=
  ⟨prodTerm,prodGrad,by norm_num,by norm_num,prod_zero,prod_lip,grad_size,@grad_change g,@prod_error g⟩

def reaction (p : Profile L K) (g : Geometry) : Component g L K where
  field X := p.field X.1
  grad X := (p.op X.1).comp (left g)
  pos := p.nonneg
  second := p.second
  zero := p.field_zero
  lip X Y := (p.lipschitz _ _).trans (mul_le_mul_of_nonneg_left (fst_le (X-Y)) p.nonneg)
  size X Z := (p.size X.1 Z.1).trans (mul_le_mul_of_nonneg_left (fst_le Z) p.nonneg)
  change X Y _R hb hR Z := (p.op_change (u := X.1) (v := Y.1) hb.1 Z.1).trans
    (mul_le_mul_of_nonneg_left (fst_le Z) (mul_nonneg p.second hR))
  remain X Y _R hb hR := (p.error (u := X.1) (v := Y.1) hb.1).trans
    (mul_le_mul_of_nonneg_left (fst_le (X-Y)) (mul_nonneg p.second hR))

end Local
end HeatSelection.Switch
