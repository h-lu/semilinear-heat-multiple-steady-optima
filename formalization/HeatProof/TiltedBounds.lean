module

public import HeatProof.SecondCorrection

/-!
# Uniform comparison of the perturbed vectors with the defining function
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
namespace Datum
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}


theorem tilt_between {A B : ℝ} {z : H g} (hg : Allowed g) (ha : 0 < A)
    (hx : Between x (2*A) (B-A)) (hy : ByWall y) (hz : ByWall z) :
    ∀ᶠ k : ℝ in 𝓝 0, Between (x+k • y+k^2 • z) A B := by
  obtain ⟨M,_,hm⟩ := hy
  obtain ⟨N,_,hn⟩ := hz
  have he : Tendsto (fun k : ℝ => |k| * M+k^2*N) (𝓝 0) (𝓝 0) := by
    have ht := show Tendsto (fun k : ℝ => k) (𝓝 0) (𝓝 0) from tendsto_id
    simpa using (ht.abs.mul_const M).add ((ht.pow 2).mul_const N)
  filter_upwards [he.eventually_le_const ha] with k hk
  filter_upwards [hx,hm,hn,dx_ae g,Lp.coeFn_add (x+k • y) (k^2 • z),Lp.coeFn_add x (k • y),
    Lp.coeFn_smul k y,Lp.coeFn_smul (k^2) z] with ξ hx hy hz hξ h₁ h₂ h₃ h₄
  rw [h₁,Pi.add_apply,h₂,Pi.add_apply,h₃,h₄,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have he : |k*y ξ+k^2*z ξ| ≤ A*wall g ξ := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg k)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hk ((wall_pos hg).mpr hξ).le)
    rw [add_mul,mul_assoc,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
  constructor <;> linarith only [hx.1,hx.2,abs_le.mp he]

theorem tilt_small (D : Datum g) (b : Bounds D) (hg : ByWall G.1) (hr : ByWall G.2) :
    ∀ᶠ k : ℝ in 𝓝 0, Between (D.tilt G k).1 b.c b.C ∧ Between (D.tilt G k).2 b.c b.C :=
  (tilt_between D.hg b.pos b.state D.conj_wall.1 hg).and
    (tilt_between D.hg b.pos b.adjoint D.conj_wall.2 hr)

theorem perturb_small (hc : 0 < c) (h : Capped x) :
    ∀ᶠ k : ℝ in 𝓝 0, BoundedBy (k • x) (c/2) := by
  obtain ⟨M,_,hm⟩ := h
  have ht : Tendsto (fun k : ℝ => ‖k‖*M) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun k : ℝ => k) (𝓝 0) (𝓝 0) from tendsto_id).norm.mul_const M
  exact (ht.eventually_le_const (half_pos hc)).mono fun k hk => (scale_bounded hm k).mono hk

end Datum
end HeatSelection.Switch
