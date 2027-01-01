module

public import HeatProof.Radial

/-!
# Divergence and boundary formulae for the three weighted vector fields
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace Carleman

variable {φ ψ w f d a b k : Space g → ℝ} {α τ : ℝ} {x : Space g} {i : Fin g.n}

def mixF (f w b d a : Space g → ℝ) : VField g :=
  fun i => (f*partialAt i w + b*coord i) + d*partialAt i a

theorem mixF_smooth (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w) (hb : ContDiff ℝ ∞ b)
    (hd : ContDiff ℝ ∞ d) (ha : ContDiff ℝ ∞ a) (i : Fin g.n) :
    ContDiff ℝ ∞ (mixF f w b d a i) :=
  ((hf.mul (smooth_partial hw i)).add (hb.mul (coord_smooth i))).add
    (hd.mul (smooth_partial ha i))

theorem div_mixF (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w) (hb : ContDiff ℝ ∞ b)
    (hd : ContDiff ℝ ∞ d) (ha : ContDiff ℝ ∞ a) :
    divF (mixF f w b d a) x = (f x * lap w x + cross f w x) +
      ((g.n:ℝ) * b x + radial b x) + (d x * lap a x + cross d a x) := by
  have h₁ (i : Fin g.n) : ContDiff ℝ ∞ (f * partialAt i w) := hf.mul (smooth_partial hw i)
  have h₂ (i : Fin g.n) : ContDiff ℝ ∞ (b * coord i) := hb.mul (coord_smooth i)
  have h₃ (i : Fin g.n) : ContDiff ℝ ∞ (d * partialAt i a) := hd.mul (smooth_partial ha i)
  have hh (i : Fin g.n) : ContDiff ℝ ∞ (f * partialAt i w + b * coord i) :=
    (h₁ i).add (h₂ i)
  have he i : partialAt i (mixF f w b d a i) x =
      (f x * partialAt i (partialAt i w) x + partialAt i f x * partialAt i w x) +
      (b x + coord i x * partialAt i b x) +
      (d x * partialAt i (partialAt i a) x + partialAt i d x * partialAt i a x) := by
    rw [mixF,partial_add (hh i) (h₃ i),partial_add (h₁ i) (h₂ i),
      partial_mul hf (smooth_partial hw i),partial_mul hb (coord_smooth i),
      partial_mul hd (smooth_partial ha i),partial_coord]
    simp only [Pi.add_apply,Pi.mul_apply,ite_true]
    ring
  simp only [divF,he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,cross,radial,flux,grad,lap,Finset.sum_apply,Finset.mul_sum]

theorem flux_mixF (f w b d a : Space g → ℝ) :
    flux (mixF f w b d a) x =
      f x * radial w x + b x * ‖x‖^2 + d x * radial a x := by
  rw [← rad_sq x]
  simp only [flux,mixF,Pi.add_apply,Pi.mul_apply,radial,grad,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cross_add (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w) (a : Space g → ℝ) :
    cross (f+w) a x = cross f a x + cross w a x := by
  simp only [cross,partial_add hf hw,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem cross_smul (hw : ContDiff ℝ ∞ w) (c : ℝ) (a : Space g → ℝ) :
    cross (c • w) a x = c * cross w a x := by
  simp only [cross,partial_smul hw,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem radial_add (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w) :
    radial (f+w) x = radial f x + radial w x := by
  simp only [radial,flux,grad,partial_add hf hw,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem radial_smul (hw : ContDiff ℝ ∞ w) (c : ℝ) :
    radial (c • w) x = c * radial w x := by
  simp only [radial,flux,grad,partial_smul hw,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Carleman
end HeatSelection
