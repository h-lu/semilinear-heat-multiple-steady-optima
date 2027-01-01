module

public import HeatProof.EntireLinear

/-!
# Bounds for the two integral equations with the neutral Jordan block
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

namespace Decay
variable (d : Decay D) {δ M K : ℝ}


def velFactor (D : Datum g) (δ : ℝ) : ℝ := 1+‖D.velCoord‖/δ
def posFactor (D : Datum g) (δ : ℝ) : ℝ := 1+(velFactor D δ+‖D.posCoord‖)/δ
def planeFactor (D : Datum g) (δ : ℝ) : ℝ :=
  ‖D.axisPair‖*posFactor D δ+‖D.conjugate‖*velFactor D δ

theorem plane_nonneg (D : Datum g) (hδ : 0 < δ) : 0 ≤ planeFactor D δ := by
  unfold planeFactor posFactor velFactor
  positivity

theorem local_increments {F : E g →L[ℝ] ℝ} {u : ℝ → ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (ht : ‖u 0‖ ≤ M) (he : u t-u 0 = ∫ r in (0:ℝ)..t, F (f r))
    (hf : ∀ r ∈ uIcc 0 t, ‖f r‖ ≤ M*Real.exp (δ*|r|)) :
    ‖u t‖ ≤ (1+‖F‖/δ)*M*Real.exp (δ*|t|) := by
  have hh := both_increments (x := fun r => F (f r)) hδ (mul_nonneg (norm_nonneg F) hM)
    (by intro r hr
        rw [mul_assoc]
        exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf r hr) (norm_nonneg F)))
  rw [sub_eq_iff_eq_add.mp he,add_mul,add_mul,one_mul,add_comm (M*_ ),div_mul_eq_mul_div]
  exact (norm_add_le _ _).trans (add_le_add hh (ht.trans (le_mul_of_one_le_right hM
    (Real.one_le_exp_iff.mpr (mul_nonneg hδ.le (abs_nonneg _))))))

theorem plane_est (hδ : 0 < δ) (h : Arc D.ref univ X f)
    (hf : ExpBound δ M f) (h₀ : ‖D.posCoord (X 0)‖ ≤ M) (h₁ : ‖D.velCoord (X 0)‖ ≤ M) :
    ExpBound δ (planeFactor D δ*M) (fun t => D.center (X t)) := by
  have hv : ExpBound δ (velFactor D δ*M) (fun t => D.velCoord (X t)) := by
    rw [h.center_form.1]
    apply (initial_bound _ hδ (hf.map D.velCoord)).mono
    unfold velFactor
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    exact add_le_add_left h₁ _
  have hq : ExpBound δ (posFactor D δ*M) (fun t => D.posCoord (X t)) := by
    rw [h.center_form.2]
    apply (initial_bound _ hδ (hv.add (hf.map D.posCoord))).mono
    unfold posFactor
    rw [add_mul,one_mul,div_mul_eq_mul_div,add_mul]
    exact add_le_add_left h₀ _
  unfold planeFactor
  rw [add_mul,mul_assoc,mul_assoc ‖D.conjugate‖]
  exact plane_bound D hq hv

def coeff (δ : ℝ) : ℝ := 1+d.C*‖D.fast‖+planeFactor D δ

theorem coeff_large (hδ : 0 < δ) : 1 ≤ d.coeff δ := by
  unfold coeff
  exact (le_add_of_nonneg_right (mul_nonneg d.cpos.le (norm_nonneg _))).trans
    (le_add_of_nonneg_right (plane_nonneg D hδ))

theorem estimate (hδ : 0 < δ) (hz : δ ≤ d.k) (h : Arc D.ref univ X f)
    (hx : Growth δ X) (hf : ExpBound δ M f) (h₀ : ‖D.posCoord (X 0)‖ ≤ M)
    (h₁ : ‖D.velCoord (X 0)‖ ≤ M) :
    ExpBound δ (d.coeff δ*M) X := by
  have he : X = (fun t => D.fast (X t))+(fun t => D.center (X t)) := by
    funext t
    rw [Pi.add_apply,D.fast_eq,sub_add_cancel]
  have hh := (d.projected hδ.le hz h hx hf).add (plane_est hδ h hf h₀ h₁)
  rw [he]
  apply hh.mono
  unfold coeff
  rw [add_mul,add_mul,one_mul,mul_assoc d.C]
  exact add_le_add_left (le_add_of_nonneg_left hf.nonneg) _

end Decay

end Spectral
end HeatSelection.Switch
