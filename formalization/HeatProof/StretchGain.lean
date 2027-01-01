module

public import HeatProof.Remainder

/-!
# Quadratic growth of the integrated state error after dilation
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
variable {d θ M L S : ℝ}

variable {hp : Model P}

theorem Stretched.difference (hz : Stretched hp d T x u z)
    (hv : StrongEquation P 0 T y (force hp.geometry u) v) (hs : 0 < s) (ht : s < T) :
    ∃ w l B J : Path g, Derivatives s T (z-y) w l ∧
      ∀ᵐ r ∂dt s T, Reaction P (z r) (B r) ∧ Reaction P (y r) (J r) ∧
        w r = (d-1) • v r + d • (l r - (B r - J r)) := by
  obtain ⟨W,L,B,hd,_,he⟩ := hz.strong s hs ht
  obtain ⟨H₀,J,hv,_,hj⟩ := hv
  refine ⟨W-v,L-H₀,B,J,hd.sub (hv.restrict hs.le le_rfl),?_⟩
  filter_upwards [he,ae_mono (dt_mono hs.le le_rfl) hj] with r h₁ h₂
  refine ⟨h₁.1,h₂.1,?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,h₁.2,← h₂.2]
  module

theorem Stretched.gain (hz : Stretched hp d T x u z)
    (hy : Heat P T x u y) (hv : StrongEquation P 0 T y (force hp.geometry u) v)
    (hd : 1/2 ≤ d) :
    (∫ r, ‖z r-y r‖^2 ∂dt 0 T) ≤
      (d-1)^2 * (∫ r, ‖v r‖^2 ∂dt 0 T) / (gap g/2)^2 := by
  let k := gap g/2
  have hg := gap_pos hp.geometry
  have hk : 0 < k := half_pos hg
  have hd' : 0 ≤ d := by linarith only [hd]
  have hc : ContinuousOn (z-y) (Icc 0 T) := hz.continuous.sub hy.2.2.1
  have h₁ := ((norm_sq_integrable hv.mem).const_mul ((d-1)^2)).div_const k
  have h₂ := (norm_sq_integrable (dt_memLp hc 2)).const_mul k
  have H := weighted_trace_bound (k := 0) hc hy.1 (h₁.sub h₂)
  simp only [zero_mul,Real.exp_zero,one_mul,zero_add] at H
  have he : ∀ s, 0 < s → s < T → ∃ w, Primitive s T (z-y) w ∧
      ∀ᵐ r ∂dt s T, 2 * ⟪(z-y) r,w r⟫_ℝ ≤
        (d-1)^2*‖v r‖^2/k - k*‖(z-y) r‖^2 := by
    intro s hs ht
    obtain ⟨w,l,B,J,hw,h⟩ := hz.difference hv hs ht
    refine ⟨w,hw.primitive,?_⟩
    filter_upwards [hw.2.2.2,h] with r hD hE
    have hY := hD.energy hp.geometry
    have hF := Reaction.monotone hp hE.1 hE.2.1
    have hG : k * ‖(z-y) r‖^2 ≤ d*(gap g*‖(z-y) r‖^2) := by
      unfold k
      linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hg.le (sq_nonneg ‖(z-y) r‖))]
    have h' : k * ‖(z-y) r‖^2 + ⟪(z-y) r,w r⟫_ℝ ≤
        ‖(z-y) r‖ * ‖(d-1) • v r‖ := by
      refine le_trans ?_ (real_inner_le_norm _ _)
      rw [hE.2.2,inner_add_right,real_inner_smul_right _ (l r - _),inner_sub_right]
      simp only [Pi.sub_apply] at hY hG ⊢
      linarith only [hG,mul_le_mul_of_nonneg_left hY hd',mul_nonneg hd' hF]
    have hl := young_sq _ _ _ _ hk h'
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hl
    exact le_sub_iff_add_le'.mpr hl
  specialize H he
  simp only [Pi.sub_apply,hz.initial,hy.2.2.2.1,sub_self,norm_zero] at H
  simp only [Pi.sub_apply] at h₂
  rw [integral_sub h₁ h₂,integral_div,integral_const_mul,integral_const_mul] at H
  apply (le_div_iff₀ (sq_pos_of_pos hk)).mpr
  refine le_trans ?_ (show k * (∫ r, ‖z r-y r‖^2 ∂dt 0 T)*k ≤
    (d-1)^2 * (∫ r, ‖v r‖^2 ∂dt 0 T) from
    (le_div_iff₀ hk).mp (by linarith only [H,sq_nonneg ‖z T-y T‖]))
  unfold k
  exact le_of_eq (by ring)

end HeatSelection
