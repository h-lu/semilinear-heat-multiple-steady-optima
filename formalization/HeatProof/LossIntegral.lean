module

public import HeatProof.LargeDoubleWell

/-!
# The exact density as an integrable function for every state
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Well
variable {D : Datum g} (w : D.Well)


def n (ξ : Space g) := w.l * D.N ξ
def v (ξ : Space g) := w.ε * Bounds.Fits.q w ξ
def density (x : H g) (ξ : Space g) := Loss.value (w.n ξ) (w.v ξ) (w.a ξ) (x ξ)
def loss (x : H g) := ∫ ξ, w.density x ξ ∂dx g

theorem n_nn (ξ : Space g) : 0 ≤ w.n ξ := mul_nonneg w.l_pos.le (D.pos ξ)

end Datum.Well
namespace Datum.Bounds.Fits
variable {D : Datum g} {b : Bounds D} {w : D.Well} (h : b.Fits w)

def integrand (x : H g) (ξ : Space g) :=
  w.l * (⟪x ξ,D.mulN (L.op w.a x) ξ⟫_ℝ - 2*⟪bump D.test ξ,Shape x ξ⟫_ℝ) +
  w.ε * (2*⟪h.Q x ξ,Shape x ξ⟫_ℝ -
    (⟪h.Q x ξ,multSlope w.a x ξ⟫_ℝ + ⟪h.Q x ξ,K.op w.a x ξ⟫_ℝ))

theorem integrand_eq (x : H g) : w.density x =ᵐ[dx g] h.integrand x := by
  filter_upwards [D.mulN_ae (L.op w.a x),h.ratio x,L.acts w.a x,K.acts w.a x,
    multSlope_ae w.a x,bump_eq D.test,Shape_ae x] with ξ hn hq hl hk hm hb hs
  simp only [integrand,Well.density,Loss.value,Well.n,Well.v,Real.inner_apply,hn,hq,hl,hk,hm,hb,hs]
  change w.l * D.N ξ * _ + _ = w.l * (x ξ * (D.N ξ * (shrink (w.a ξ) * x ξ)) - _) +
    w.ε * (_ - (_ + q w ξ * x ξ * (secant (w.a ξ) * x ξ)))
  ring

include h in
theorem integrable (x : H g) : Integrable (w.density x) (dx g) := by
  apply Integrable.congr _ (h.integrand_eq x).symm
  exact (((L2.integrable_inner _ _).sub' ((L2.integrable_inner _ _).const_mul _)).const_mul _).add
    ((((L2.integrable_inner _ _).const_mul _).sub'
      ((L2.integrable_inner _ _).add (L2.integrable_inner _ _))).const_mul _)

theorem loss_eq (x : H g) :
    w.loss x = w.l * (⟪x,D.mulN (L.op w.a x)⟫_ℝ - D.readout x) +
      w.ε * (2*⟪h.Q x,Shape x⟫_ℝ -
        (⟪h.Q x,multSlope w.a x⟫_ℝ + ⟪h.Q x,K.op w.a x⟫_ℝ)) := by
  rw [Well.loss,integral_congr_ae (h.integrand_eq x)]
  have h₁ := (L2.integrable_inner x (D.mulN (L.op w.a x))).sub'
    ((L2.integrable_inner (bump D.test) (Shape x)).const_mul (2:ℝ))
  have h₂ := (L2.integrable_inner (h.Q x) (multSlope w.a x)).add
    (L2.integrable_inner (𝕜 := ℝ) (h.Q x) (K.op w.a x))
  simp only [Pi.add_def] at h₂
  unfold integrand
  rw [integral_add (h₁.const_mul w.l)
    ((((L2.integrable_inner _ _).const_mul _).sub' h₂).const_mul w.ε),
    integral_const_mul,integral_const_mul,integral_sub (L2.integrable_inner _ _)
      ((L2.integrable_inner _ _).const_mul _),
    integral_sub ((L2.integrable_inner _ _).const_mul _) h₂,
    integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _),
    integral_const_mul,integral_const_mul]
  rfl

include h in
theorem tie : w.loss w.a = 0 := by
  rw [h.loss_eq,h.recover,shrink_action,secant_action,
    real_inner_comm (multSlope _ _), (multSlope_ae _).symm]
  linarith only [w.tie,w.balance]

end Datum.Bounds.Fits
end HeatSelection.Switch
