module

public import HeatProof.GraphTangent

/-!
# Quadratic errors in the doubled exponential weight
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


theorem Growth_double (hδ : 0 ≤ δ) (hx : Growth δ X) : Growth (2*δ) X := by
  obtain ⟨_,_,h⟩ := hx
  exact (h.raise (by linarith only [hδ] : δ ≤ 2*δ)).growth

def coeff2 (d : Decay D) (δ : ℝ) := 2*d.coeff (2*δ)*(smoothFactor d δ*(2*d.coeff δ))

include P in
theorem coeff2_nn : 0 ≤ coeff2 d δ := by
  have hm := (zero_le_one.trans (d.coeff_large P.pos))
  have hn := (zero_le_one.trans (d.coeff_large (mul_pos two_pos P.pos)))
  have hh := smooth_nn (P := P)
  unfold coeff2
  positivity

include j in
theorem quadratic (h : Arc D.ref univ X f) (hx : Growth δ X) (hc : coords D (X 0) = 0)
    (hY : ExpBound δ (2*d.coeff δ*‖v‖) Y)
    (he : ∀ t, ‖f t‖ ≤ L*‖X t‖+A*(smoothFactor d δ*‖u‖*Real.exp (δ*|t|))*‖Y t‖) :
    ‖X 0‖ ≤ coeff2 d δ*A*‖u‖*‖v‖ := by
  let R := A*(smoothFactor d δ*‖u‖)*(2*d.coeff δ*‖v‖)
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg j.nonneg
    (mul_nonneg (smooth_nn (P := P)) (norm_nonneg _))) hY.nonneg
  have ht := (coordinates_le D (X 0)).mp (show ‖coords D (X 0)‖ ≤ R by
    rw [hc,norm_zero];exact hR)
  have hh := d.absorb (mul_pos two_pos P.pos) j.twice P.nonneg j.small h
    (Growth_double P.pos.le hx) ht.1 ht.2 (by
      intro t
      apply (he t).trans
      apply add_le_add_right
      apply (mul_le_mul_of_nonneg_left (hY t) (mul_nonneg j.nonneg (mul_nonneg
        (mul_nonneg (smooth_nn (P := P)) (norm_nonneg _)) (Real.exp_pos _).le))).trans
      rw [show 2*δ*|t| = δ*|t|+δ*|t| by ring,Real.exp_add]
      unfold R
      exact le_of_eq (by ring))
  apply hh.at_zero.trans
  unfold coeff2 R
  exact le_of_eq (by ring)

theorem error (x y : Phase) :
    ‖P.lift y-P.lift x-j.tangent x (y-x)‖ ≤ coeff2 d δ*A*‖y-x‖*‖y-x‖ := by
  let Z := j.variation x (y-x)
  have hz := j.linearized x (y-x)
  have he := ((P.entire y).1.sub (P.entire x).1).sub hz.arc
  apply j.quadratic (X := P.path y-P.path x-Z) he
    ((P.path_bound y x).growth.sub hz.growth) _ (P.path_bound y x)
  · intro t
    have h₁ := j.remain (P.path_sup y x t)
    let K := j.J (P.path x t)
    let W := P.path y t-P.path x t
    have hh : P.field (P.path y t)-P.field (P.path x t)-K (Z t) =
        K (W-Z t)+(P.field (P.path y t)-P.field (P.path x t)-K W) := by
      rw [map_sub]
      abel
    simp only [Pi.sub_apply,Function.comp_apply,source]
    rw [show P.field (P.path y t)-P.field (P.path x t)-j.J (P.path x t) (j.variation x (y-x) t) =
        _ from hh]
    exact (norm_add_le _ _).trans (add_le_add (j.apply_bound _ _) h₁)
  · change coords D (P.lift y-P.lift x-j.tangent x (y-x)) = 0
    simp

end Jet

end Sheet

end Spectral
end HeatSelection.Switch
