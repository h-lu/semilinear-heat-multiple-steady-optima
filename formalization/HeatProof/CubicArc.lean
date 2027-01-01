module

public import HeatProof.IntervalCompare

/-!
# Monotonicity and the first integral for stationary exterior profiles
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}

structure Arc (l : ℝ) (u v : ℝ → ℝ) : Prop extends
    Equation 0 l u v (fun x => u x^3) where
  wall : u 0 = 0

theorem Arc.neg (hy : Arc l u v) : Arc l (fun x => -u x) (fun x => -v x) := by
  refine ⟨⟨hy.first.neg,hy.second.neg.congr (Eventually.of_forall fun x => ?_)⟩,by simp [hy.wall]⟩
  ring

theorem Arc.order (hy : Arc l u v) (h₀ : 0 ≤ v 0) (hl : 0 ≤ l) :
    MonotoneOn u (Icc 0 l) ∧ MonotoneOn v (Icc 0 l) := by
  have h := hy.compare hy.wall.ge h₀ ((hy.cont hl).pow 2)
    (Eventually.of_forall fun x => ⟨sq_nonneg _,by dsimp; exact le_of_eq (by ring)⟩)
  exact ⟨increasing hy.first ((dt_ae_closed 0 l).mono fun x hx => (h _ hx).2),
    increasing hy.second ((dt_ae_closed 0 l).mono fun x hx => pow_nonneg (h _ hx).1 _)⟩

theorem primitive_one (a b : ℝ) : Primitive a b (fun x => x) (fun _ => 1) := by
  refine ⟨integrable_const _,?_⟩
  intro t ht
  simp [integral_const,dt_univ ht.1]

theorem Arc.lower (hy : Arc l u v) (h₀ : 0 ≤ v 0) (ht : t ∈ Icc 0 l) :
    v 0*t ≤ u t := by
  have hl := ht.1.trans ht.2
  apply integrate_le ((primitive_one 0 l).const_mul (v 0)) hy.first
    (by simp [hy.wall]) _ t ht
  filter_upwards [dt_ae_closed 0 l] with x hx
  rw [mul_one]
  exact (hy.order h₀ hl).2 (left_mem_Icc.mpr hl) hx hx.1

theorem Arc.upper (hy : Arc l u v) (h₀ : 0 ≤ v 0) (ht : t ∈ Icc 0 l) :
    u t ≤ v t*t := by
  have h := hy.order h₀ (ht.1.trans ht.2)
  apply integrate_le (hy.first.restrict le_rfl ht.2) ((primitive_one 0 t).const_mul (v t))
    (by simp [hy.wall]) _ t (right_mem_Icc.mpr ht.1)
  filter_upwards [dt_ae_closed 0 t] with x hx
  rw [mul_one]
  exact h.2 ⟨hx.1,hx.2.trans ht.2⟩ ht hx.2

theorem Arc.energy (hy : Arc l u v) (ht : t ∈ Icc 0 l) :
    v t^2 = v 0^2+u t^4/2 := by
  have hl := ht.1.trans ht.2
  have h₂ := hy.first.prod hy.first hl
  have h₄ := h₂.prod h₂ hl
  have h := ((hy.second.prod hy.second hl).const_mul 2).sub h₄
  have hh : ∀ᵐ x ∂dt 0 t,
      (2*(u x ^ 3 * v x + v x * u x ^ 3) -
       ((v x * u x + u x * v x) * (u x * u x) + u x * u x * (v x * u x + u x * v x))) = 0 :=
    Eventually.of_forall fun x => by ring
  have h' := (h.restrict le_rfl ht.2).change ht.1
  simp only [Pi.sub_apply,hy.wall] at h'
  rw [integral_congr_ae hh,MeasureTheory.integral_zero] at h'
  linarith only [h']

end HeatSelection.Cubic
