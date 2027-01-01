module

public import HeatProof.InteriorBarrier

/-!
# Comparison with a subsolution away from an interior neighborhood
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


variable {u v h k : H g} {α δ M c : ℝ} {x z : Space g}

theorem elliptic_max (hg : Allowed g) (hd : Dirichlet u h) (hc : 0 < c)
    (hle : ∀ᵐ ξ ∂dx g, 0 < u ξ → c * u ξ ≤ h ξ) : ∀ᵐ ξ ∂dx g, u ξ ≤ 0 := by
  have h₁ := Barrier.nonpos (v := c • u) (le_refl 0) hd (by
    filter_upwards [hle,Lp.coeFn_smul c u] with ξ hu hs
    rwa [hs,Pi.smul_apply,smul_eq_mul])
  rw [real_inner_smul_right] at h₁
  have h₂ := Barrier.support hg (le_refl 0) u 0
  have hz := (Barrier.energy_zero (g := g) hg (le_refl 0) 0).mpr (by
    filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ hξ using hξ.le)
  rw [zero_sub,inner_neg_right,hz] at h₂
  exact (Barrier.energy_zero hg (le_refl 0) u).mp
    (le_antisymm (by linarith only [h₂,nonpos_of_mul_nonpos_right h₁ hc])
      (Barrier.energy_nonneg hg (le_refl 0) u))

theorem elliptic_le (hg : Allowed g) (hu : Dirichlet u h) (hv : Dirichlet v k)
    (hc : 0 < c) (hle : ∀ᵐ ξ ∂dx g, v ξ < u ξ → c * (u ξ - v ξ) ≤ h ξ - k ξ) :
    ∀ᵐ ξ ∂dx g, u ξ ≤ v ξ := by
  have he := elliptic_max hg (hu.sub hv) hc (by
    filter_upwards [hle,Lp.coeFn_sub u v,Lp.coeFn_sub h k] with ξ ha hb he
    rwa [hb,he,Pi.sub_apply,Pi.sub_apply,sub_pos])
  filter_upwards [he,Lp.coeFn_sub u v] with ξ he hv
  exact sub_nonpos.mp (hv.ge.trans he)

theorem lower_wall (hg : Allowed g) (hM : 0 < M) (hz : z ∈ domain g) (hδ : 0 < δ) :
    ∃ α : ℝ, 0 < α ∧ ∀ x ∈ domain g, δ ≤ dist x z →
      M * ((wall g * gauss α z) x) ≤ lap (wall g * gauss α z) x := by
  let α := 1+(M+2*(g.n:ℝ)+4)/δ^2
  have ha : 1 ≤ α := le_add_of_nonneg_right (by positivity)
  have hap := zero_lt_one.trans_le ha
  refine ⟨α,hap,?_⟩
  intro x hx hxd
  rw [dist_eq_norm] at hxd
  have hh : M+2*(g.n:ℝ)+4 ≤ α*‖x-z‖^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hxd 2) hap.le)
    dsimp only [α]
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  have hf : M ≤ 4*α^2*‖x-z‖^2 - 2*α*g.n - 4*α := by
    linarith only [mul_le_mul_of_nonneg_left hh hap.le,
      mul_le_mul_of_nonneg_right ha hM.le,show 0 ≤ α^2*‖x-z‖^2 by positivity]
  have ht : 0 ≤ 4*α*‖x-z‖^2 - 2*g.n := by
    linarith only [hh,hM,show 0 ≤ α*‖x-z‖^2 by positivity]
  have hw := (wall_pos hg).mpr hx
  have hb := (wall_pos hg).mpr hz
  rw [lap_barrier,Pi.mul_apply,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left hf hw.le,ht,mul_pos hap hb]

end HeatSelection.Switch
