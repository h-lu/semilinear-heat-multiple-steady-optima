module

public import HeatProof.EarlyVisit

/-!
# Detection of an excursion by the principal state functional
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
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

variable {τ L U K T M R : ℝ} {X Y : ℝ → E g} {z : ℝ → Spectral.Phase}


def Readable (_h : Patch m w d a δ) :=
  3*‖D.read‖*Sheet.slopeFactor d δ*w.params.L a * ratio m ≤ 1/4

theorem readable_lim (m : Margin b) (d : Decay D) (δ : ℝ) :
    ∀ᶠ z in D.localizing, ∀ h : Patch m z.2 d z.1 δ, h.Readable := by
  have ht := (D.L_lim.const_mul (3*‖D.read‖*Sheet.slopeFactor d δ)).mul_const (ratio m)
  rw [mul_zero,zero_mul] at ht
  exact (ht.eventually_le_const (by norm_num : (0:ℝ)<1/4)).mono fun _ hh _ => hh

theorem read_zero (x : Spectral.Phase) :
    |D.read (h.restore x) - x.1*w.heading.1| ≤
      (3*‖D.read‖*Sheet.slopeFactor d δ*w.params.L a)*‖x‖ := by
  have he : h.restore 0 = 0 := h.restore_point false
  simpa only [he,sub_zero,Prod.fst_zero] using h.read_error x 0

theorem product_short (hq : |q| ≤ h.extent) : |wellsProduct w q| ≤ |q| := by
  rw [wellsProduct,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_of_pos w.d_pos]
  linarith only [hq,h.extent_lt,h.scale]

theorem detected {η c : ℝ} (u : h.Flat η) (hr : h.Readable)
    (hx : ‖x‖ ≤ h.extent) (hc : 0 < c)
    (he : h.energy x ≤ D.inertia/4*c^2) (hp : 3*c ≤ D.read (h.restore x)) :
    c ≤ x.1 := by
  obtain ⟨q,v⟩ := x
  have hq : |q| ≤ h.extent := (max_le_iff.mp hx).1
  have hv : |v| ≤ h.extent := (max_le_iff.mp hx).2
  have hj := u.vel_near hq hv hc.le he
  have heq : ‖(q,v)‖ ≤ ratio m * (|q|+c) := by
    have hg := mul_le_mul_of_nonneg_left (h.product_short hq) (ratio_pos m).le
    have hb := le_mul_of_one_le_left hc.le (ratio_ge m)
    have hl := le_mul_of_one_le_left (abs_nonneg q) (ratio_ge m)
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    apply max_le <;> linarith only [hj,hg,hb,hl,hc,abs_nonneg q]
  have hl : D.read (h.restore (q,v))-q*w.heading.1 ≤ 1/4*(|q|+c) := by
    apply (le_abs_self _).trans ((h.read_zero _).trans ?_)
    have hg := Sheet.slope_nn d h.planeLift.pos
    have hk : 0 ≤ w.params.L a := h.planeLift.nonneg
    exact (mul_le_mul_of_nonneg_left heq (by positivity)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr (by positivity))
  change c ≤ q
  rcases le_total q 0 with hn|hn
  · rw [abs_of_nonpos hn] at hl
    linarith only [hp,hl,hc,mul_le_mul_of_nonpos_left h.first hn,hn]
  rw [abs_of_nonneg hn] at hl
  linarith only [hp,hl,hc,mul_le_mul_of_nonneg_left h.head_le hn]

end Datum.Bounds.Patch
end HeatSelection.Switch
