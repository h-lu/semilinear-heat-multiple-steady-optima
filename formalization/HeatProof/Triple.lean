module

public import HeatProof.SteadyAdjoint

/-!
# The steady optimality system for every global steady minimum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}
variable {L : ℝ}

theorem Steady.increment (ha : Steady P a u) (hb : Steady P b v) (hp : Model P)
    (hj : SteadyAdjoint P a p) (ht : TaylorBound P R L) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hc : BoundedBy a R) (hx : BoundedBy b R) (hD : BoundedBy p A) :
    running P b v - running P a u ≤
      ⟪u + cut (du_le_dx hp.geometry) p,v-u⟫_ℝ + (1/2 + (P.β/2+A*L)/gap g^2) * ‖v-u‖^2 := by
  obtain ⟨h₁,J,hd,hj',he⟩ := (steady_iff_drift hp.geometry).mp ha
  obtain ⟨h₂,B,hd',hb',he'⟩ := (steady_iff_drift hp.geometry).mp hb
  obtain ⟨l,hl,her⟩ := hj
  have h₀ : ∀ᵐ ξ ∂dx g, -(0:H g) ξ - l ξ + deriv P.f (a ξ) * p ξ = source P a ξ := by
    filter_upwards [her,Lp.coeFn_zero ℝ 2 (dx g)] with ξ h h'
    simpa only [h',Pi.zero_apply,neg_zero,zero_sub] using h
  have hi := gradient_point hp ht u v hc hx hj' hb' hD h₀ hl (hd'.sub hd)
  have heq : inject hp.geometry (v-u) + (h₂-h₁) - (B-J) = 0 := by
    rw [map_sub,he,he'];abel
  rw [heq,inner_zero_right,inner_zero_left] at hi
  have h := pow_le_pow_left₀ (mul_nonneg (gap_pos hp.geometry).le (norm_nonneg _))
    (hb.stability ha hp) 2
  rw [mul_pow] at h
  have hm := mul_le_mul_of_nonneg_left
    ((le_div_iff₀' (sq_pos_of_pos (gap_pos hp.geometry))).mpr h)
    (add_nonneg (half_pos hp.beta_pos).le (mul_nonneg hA hL))
  simp only [div_eq_mul_inv] at hm ⊢
  linarith only [hi,hm]

theorem steady_stationary (hp : Model P) (ha : (a,u) ∈ optima P)
    (hj : SteadyAdjoint P a p) :
    u = -cut (du_le_dx hp.geometry) p := by
  let G := u + cut (du_le_dx hp.geometry) p
  let M := ‖u‖+‖G‖
  obtain ⟨A,hA,hp'⟩ := hj.bounded hp
  obtain ⟨L,hL,ht⟩ := hp.taylor_bound (smoothSize g (M/gap g) M)
  let D := (P.β/2+A*L)/gap g^2
  have hβ := hp.beta_pos
  have hg := gap_pos hp.geometry
  have hD : 0 < D := by unfold D;positivity
  let d := 1/(1+2*D)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  let v := u - d • G
  have hv : ‖v‖ ≤ M := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd.le]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hd')
  obtain ⟨b,hb,_⟩ := hp.steady_exists v
  have hu : ‖u‖ ≤ M := le_add_of_nonneg_right (norm_nonneg _)
  have hh := ha.1.increment hb hp hj ht hL hA (ha.1.bound hp hu) (hb.bound hp hv) hp'
  have hi := (sub_nonneg.mpr (ha.2 _ _ hb)).trans hh
  change 0 ≤ ⟪G,v-u⟫_ℝ + (1/2 + D) * ‖v-u‖^2 at hi
  rw [show v-u = (-d) • G by simp [v],real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,← mul_assoc,← add_mul] at hi
  have he : -d + (1/2 + D)*d^2 = -d/2 := by unfold d; field_simp; ring
  rw [he] at hi
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (le_of_not_gt fun h => (mul_neg_of_neg_of_pos (by linarith only [hd]) h).not_ge hi)
      (sq_nonneg ‖G‖))))

theorem Model.triple (hp : Model P) (ha : a ∈ wells P) :
    ∃ u p, Triple P a u p := by
  obtain ⟨⟨x,u⟩,hu,hx⟩ := ha
  change x = a at hx
  subst x
  obtain ⟨p,hp',_⟩ := (hu.1.bound hp le_rfl).steady_adjoint hp
  refine ⟨u,p,hu,hp',?_⟩
  rw [steady_stationary hp hu hp']
  filter_upwards [Lp.coeFn_neg (cut (du_le_dx hp.geometry) p),cut_ae (du_le_dx hp.geometry) p]
    with ξ h₁ h₂
  rw [h₁,Pi.neg_apply,h₂]

end HeatSelection
