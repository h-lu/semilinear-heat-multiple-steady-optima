module

public import HeatProof.SlopeField

/-!
# The exact reduced right hand side for the shifted stationary adjoint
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


def load := w.l • D.mulN (Slope w.a) - w.β • outside g w.a -
    w.ε • multSlope w.a w.r

theorem load_ae :
    ∀ᵐ ξ ∂dx g, w.load ξ = w.l*D.N ξ*slope (w.a ξ) -
      w.β*((exterior g).indicator (fun _ => 1) ξ)*w.a ξ - w.ε*slope (w.a ξ)*w.r ξ := by
  filter_upwards [Lp.coeFn_sub (w.l • D.mulN (Slope w.a) - w.β • outside g w.a)
    (w.ε • multSlope w.a w.r),Lp.coeFn_sub (w.l • D.mulN (Slope w.a)) (w.β • outside g w.a),
    Lp.coeFn_smul w.l (D.mulN (Slope w.a)),Lp.coeFn_smul w.β (outside g w.a),
    Lp.coeFn_smul w.ε (multSlope w.a w.r),multSlope_ae w.a w.r,outside_ae g w.a,
    D.mulN_ae (Slope w.a),Slope_ae w.a] with ξ ha hb hc hd he hf hh hj hk
  simp only [load,ha,hb,Pi.sub_apply,hc,hd,he,Pi.smul_apply,smul_eq_mul,hf,hh,hj,hk,mul_assoc]

theorem adjoint_graph : Dirichlet w.r (w.r - w.load) := by
  obtain ⟨h,hh,he⟩ := base_adjoint D.test w.ep w.bp w.l
  obtain ⟨k,hk,hp⟩ := (show SteadyAdjoint (family g D.N w.ε w.β w.l) w.a w.p
    from w.triple.2.1)
  have hq : w.r - w.load = h-k := by
    apply Lp.ext
    filter_upwards [he,hp,w.load_ae,Lp.coeFn_sub w.r w.load,Lp.coeFn_sub h k,
      Lp.coeFn_sub (basePrice D.test w.ε w.l) w.p,base_ae D.test w.ε w.l,
      Lp.coeFn_zero ℝ 2 (dx g)] with ξ he hp hl h₁ h₂ h₃ h₄ h₀
    have ha : w.r ξ = (w.l/w.ε)*D.N ξ - w.p ξ := by
      rw [r,h₃,Pi.sub_apply,h₄]
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,hl,ha]
    rw [reaction_deriv,h₀,Pi.zero_apply,slope_zero,h₄,source] at he
    rw [reaction_deriv,source] at hp
    have hh : w.ε*slope (w.a ξ)*(w.l/w.ε*D.N ξ) = w.l*D.N ξ*slope (w.a ξ) := by
      have hε := w.ep
      field_simp
    by_cases hi : ξ ∈ exterior g
    · rw [indicator_of_mem hi,residual,h₀,Pi.zero_apply] at he
      rw [indicator_of_mem hi,residual] at hp
      rw [indicator_of_mem hi]
      simp only [family] at he hp
      linarith only [he,hp,hh]
    rw [indicator_of_notMem hi] at he hp ⊢
    linarith only [he,hp,hh]
  rw [hq]
  exact hh.sub hk

theorem recovers : w.r = greenMap D.hg w.load := ((green_iff D.hg).mpr w.adjoint_graph).symm

theorem balance :
    w.d^2 + w.β*‖observe g w.a‖^2 = w.l * ⟪w.a,D.mulN (Slope w.a)⟫_ℝ -
      w.ε*(⟪w.a,multSlope w.a w.r⟫_ℝ - ⟪w.r,Shape w.a⟫_ℝ) := by
  have h := w.state_graph.symm_inner w.adjoint_graph
  rw [inner_sub_right,inner_sub_left,inner_add_left,real_inner_smul_left,inject_inner,
    w.feedback,real_inner_self_eq_norm_sq,real_inner_comm w.r (Shape _),load,
    inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,outside_inner] at h
  unfold d
  linarith only [h]

end Datum.Well
end HeatSelection.Switch
