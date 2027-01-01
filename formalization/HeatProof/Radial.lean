module

public import HeatProof.BallFlux

/-!
# Calculus of radial derivatives and gradients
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

theorem partial_sum (F : VField g) (h : ∀ i, ContDiff ℝ ∞ (F i)) (i : Fin g.n) :
    partialAt i (fun x => ∑ j, F j x) x = ∑ j, partialAt i (F j) x := by
  simp only [partialAt,fderiv_fun_sum (A := F)
    (fun j _ => (h j).differentiable (by simp) x),sum_apply]

theorem radial_mul (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) :
    radial (w*f) x = w x * radial f x + f x * radial w x := by
  simp only [radial,flux,grad,partial_mul hw hf,Pi.add_apply,Pi.mul_apply,
    mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem cross_mul (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) (b : Space g → ℝ) :
    cross (w*f) b x = w x * cross f b x + f x * cross w b x := by
  simp only [cross,partial_mul hw hf,Pi.add_apply,Pi.mul_apply,add_mul,
    Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem lap_mul (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) :
    lap (w*f) x = w x * lap f x + f x * lap w x + 2 * cross w f x := by
  simp only [lap,Finset.sum_apply,cross,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partial_mul hw hf,partial_add (φ := w * partialAt i f) (ψ := f * partialAt i w)
    (hw.mul (smooth_partial hf i)) (hf.mul (smooth_partial hw i)),
    partial_mul hw (smooth_partial hf i),partial_mul hf (smooth_partial hw i)]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

theorem partial_radial (hw : ContDiff ℝ ∞ w) (i : Fin g.n) :
    partialAt i (radial w) x = partialAt i w x + radial (partialAt i w) x := by
  have h j : ContDiff ℝ ∞ (coord j * partialAt j w) :=
    (coord_smooth j).mul (smooth_partial hw j)
  rw [show radial w = (fun x => ∑ j, (coord j * partialAt j w) x) from rfl,
    partial_sum _ h]
  simp only [partial_mul (coord_smooth _) (smooth_partial hw _),Pi.add_apply,
    Pi.mul_apply,partial_coord,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,partial_comm hw i]
  rw [add_comm]
  rfl

theorem partial_cross_self (hw : ContDiff ℝ ∞ w) (i : Fin g.n) :
    partialAt i (cross w w) x = 2 * cross w (partialAt i w) x := by
  have h j : ContDiff ℝ ∞ (partialAt j w * partialAt j w) :=
    (smooth_partial hw j).mul (smooth_partial hw j)
  rw [show cross w w = (fun x => ∑ j, (partialAt j w * partialAt j w) x) from rfl,
    partial_sum _ h]
  simp only [partial_mul (smooth_partial hw _) (smooth_partial hw _),Pi.add_apply,
    Pi.mul_apply,partial_comm hw i,← two_mul,← Finset.mul_sum]
  rfl

theorem cross_radial (hw : ContDiff ℝ ∞ w) :
    2 * cross (radial w) w x = 2 * cross w w x + radial (cross w w) x := by
  have h₁ : cross (radial w) w x =
      cross w w x + ∑ i, ∑ j, partialAt i w x * (coord j x * partialAt j (partialAt i w) x) := by
    simp only [cross,partial_radial hw,add_mul,Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm,radial,flux,Finset.mul_sum];rfl
  rw [h₁,mul_add,Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  congr 1
  simp only [radial,flux,grad,partial_cross_self hw,cross,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [partial_comm hw j i]
  ring

end Carleman
end HeatSelection
