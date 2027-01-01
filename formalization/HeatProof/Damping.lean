module

public import HeatProof.Product

/-!
# The zero-initial-data damped heat equation and its exact L² gain
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {p q w : Path g} {R K A : ℝ}

theorem Primitive.gain (hy : Primitive 0 T y v) (ht : 0 ≤ T)
    (h₀ : y 0 = 0) (hW : MemLp W 2 (dt 0 T)) (hk : 0 < k)
    (he : ∀ᵐ t ∂dt 0 T, k * ‖y t‖^2 + ⟪y t,v t⟫_ℝ ≤ ‖y t‖ * ‖W t‖) :
    k^2 * (∫ r, ‖y r‖^2 ∂dt 0 T) ≤ ∫ r, ‖W r‖^2 ∂dt 0 T := by
  have h₁ := (norm_sq_integrable hW).div_const k
  have h₂ := (norm_sq_integrable (dt_memLp (hy.continuous ht) 2)).const_mul k
  have h := hy.energy_bound ht (h₁.sub h₂) (he.mono fun _ hr =>
    le_sub_iff_add_le'.mpr (young_sq _ _ _ _ hk hr))
  simp only [Pi.sub_apply] at h
  rw [h₀,norm_zero,integral_sub h₁ h₂,integral_div,integral_const_mul] at h
  have h' := (le_div_iff₀ hk).mp ((le_sub_iff_add_le.mp h))
  linarith only [h',mul_nonneg (sq_nonneg ‖y T‖) hk.le]

def Damped (K T : ℝ) (W y v h : Path g) : Prop :=
  y 0 = 0 ∧ Derivatives 0 T y v h ∧ ∀ᵐ t ∂dt 0 T, v t - h t + K • y t = W t

theorem damped_solve (hg : Allowed g) (hk : 0 ≤ K) (ht : 0 ≤ T)
    (hw : MemLp W 2 (dt 0 T)) :
    ∃ y v h, Damped K T W y v h ∧ (∫ r, ‖v r‖^2 ∂dt 0 T) ≤ ∫ r, ‖W r‖^2 ∂dt 0 T := by
  let P : Problem g := ⟨1,fun r => K*r,0⟩
  have hp : Model P :=
    ⟨hg,one_pos,contDiff_const.mul contDiff_id,fun _ _ h => mul_le_mul_of_nonneg_left h hk,
      mul_zero K,MemLp.zero⟩
  obtain ⟨y,v,h₀,⟨h,F,hv,_,he⟩,hm⟩ := hp.zero_solve ht hw
  refine ⟨y,v,h,⟨h₀,hv,?_⟩,hm⟩
  filter_upwards [he] with r hr
  have hf : F r = K • y r :=
    Lp.ext (EventuallyEq.trans hr.1 (Lp.coeFn_smul K (y r)).symm)
  rw [← hf]
  exact hr.2

theorem Damped.sub {l : Path g} (hy : Damped K T W y v h) (hz : Damped K T F z w l) :
    Damped K T (W-F) (y-z) (v-w) (h-l) := by
  refine ⟨by rw [Pi.sub_apply,hy.1,hz.1,sub_self],hy.2.1.sub hz.2.1,?_⟩
  filter_upwards [hy.2.2,hz.2.2] with r hr hs
  simp only [Pi.sub_apply,← hr,← hs,smul_sub]
  abel

theorem Damped.gain (hy : Damped K T W y v h) (hg : Allowed g) (hk : 0 ≤ K)
    (ht : 0 ≤ T) (hw : MemLp W 2 (dt 0 T)) :
    (gap g + K)^2 * (∫ r, ‖y r‖^2 ∂dt 0 T) ≤ ∫ r, ‖W r‖^2 ∂dt 0 T := by
  apply hy.2.1.primitive.gain ht hy.1 hw (add_pos_of_pos_of_nonneg (gap_pos hg) hk)
  filter_upwards [hy.2.1.2.2.2,hy.2.2] with t hd he
  refine le_trans ?_ (real_inner_le_norm (y t) (W t))
  rw [← he,inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [hd.energy hg]

end HeatSelection
