module

public import HeatProof.IncrementCap

/-!
# Secant of the actual tracking feedback and a uniform order error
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
namespace Datum.Well
variable {D : Datum g} {w : D.Well} {K T z M C s t r k e a b c d : ℝ}
    {X Y : ℝ → E g} {S : Set ℝ} {p : Mode g}


theorem slope_between (x y : ℝ) :
    ∃ r ∈ uIcc x y, slope x - slope y = bend r*(x-y) := by
  have aux (x y : ℝ) (h : y < x) :
      ∃ r ∈ Icc y x, slope x-slope y = bend r*(x-y) := by
    obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope slope bend h
      slope_lip.continuous.continuousOn (fun r _ => slope_deriv r)
    exact ⟨r,Ioo_subset_Icc_self hr,(eq_div_iff (sub_pos.mpr h).ne').mp he |>.symm⟩
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨r,hr,he⟩ := aux y x h
    rw [uIcc_of_le h.le]
    exact ⟨r,hr,by linarith only [he]⟩
  · exact ⟨x,left_mem_uIcc,by rw [h,sub_self,sub_self,mul_zero]⟩
  rw [uIcc_of_ge h.le]
  exact aux _ _ h

def defectSize (ε C M : ℝ) := ε*(C+2)*M

theorem load_increment_error {x y p q l χ : ℝ} (he : 0 < ε) (hb : 0 < β) (hu : β ≤ ε)
    (hc : 0 ≤ C) (hh : χ ∈ Icc (0:ℝ) 1)
    (hq : |q| ≤ C) (hy : |z*(x-y)| ≤ M) (hp : |z*(p-q)| ≤ M)
    (hs : slope x-slope y = bend r*(x-y)) :
    |z*((l*slope x-β*χ*x-ε*slope x*p)-(l*slope y-β*χ*y-ε*slope y*q)) -
      l*bend r*(z*(x-y))| ≤ defectSize ε C M := by
  have h₁ : |β*χ*(z*(x-y))| ≤ ε*M := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hb.le hh.1)]
    exact mul_le_mul ((mul_le_of_le_one_right hb.le hh.2).trans hu) hy
      (abs_nonneg _) he.le
  have h₂ : |ε*slope x*(z*(p-q))| ≤ ε*M := by
    rw [abs_mul,abs_mul,abs_of_pos he]
    exact mul_le_mul (mul_le_of_le_one_right he.le (slope_bound _)) hp (abs_nonneg _) he.le
  have h₃ : |ε*q*bend r*(z*(x-y))| ≤ ε*C*M := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos he]
    exact mul_le_mul ((mul_le_of_le_one_right (by positivity) (Local.bend_bound _)).trans
      (mul_le_mul_of_nonneg_left hq he.le)) hy (abs_nonneg _) (by positivity)
  unfold defectSize
  have h₄ := congrArg (fun u => z*(l-ε*q)*u) hs
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,h₄]

end Datum.Well
end HeatSelection.Switch
