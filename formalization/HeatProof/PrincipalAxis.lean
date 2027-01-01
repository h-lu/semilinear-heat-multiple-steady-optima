module

public import HeatProof.LeadingInput

/-!
# The unique positive unit direction and its state and costate
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable (D : Datum g)


def first := D.oriented.choose
def Y := transfer D.hg D.first
def P := D.back D.Y

theorem first_top : D.Principal D.first := D.oriented.choose_spec.1
theorem first_nonneg : ∀ᵐ ξ ∂du g, 0 ≤ D.first ξ := D.oriented.choose_spec.2
theorem first_norm : ‖D.first‖ = 1 := D.first_top.1
theorem first_ne : D.first ≠ 0 := norm_pos_iff.mp (D.first_norm.symm ▸ one_pos : 0 < ‖D.first‖)

theorem Y_graph : Dirichlet D.Y (D.Y-inject D.hg D.first) := transfer_graph D.hg D.first
theorem Y_pos : ∀ᵐ ξ ∂dx g, 0 < D.Y ξ := transfer_pos D.hg D.first_nonneg D.first_ne
theorem Y_unit : D.threshold * D.moment D.Y = 1 := D.first_top.2

theorem P_graph : Dirichlet D.P (D.P-D.threshold • D.mulN D.Y) :=
  green_graph D.hg _

theorem P_control : cut (du_le_dx D.hg) D.P = D.first := D.leading D.first_top

theorem P_ne : D.P ≠ 0 := fun h => D.first_ne (by rw [← D.P_control,h,map_zero])

theorem P_strict {p : Space g → ℝ} (hp : Values D.P p) : ∀ ξ ∈ domain g, 0 < p ξ := by
  refine strong_pos D.hg D.P_graph one_pos ?_ D.P_ne hp
  filter_upwards [D.Y_pos,D.mulN_ae D.Y,Lp.coeFn_sub D.P (D.threshold • D.mulN D.Y),
    Lp.coeFn_smul D.threshold (D.mulN D.Y)] with ξ hy hm hs he
  rw [hs,Pi.sub_apply,he,Pi.smul_apply,smul_eq_mul,hm,one_mul]
  exact sub_le_self _ (mul_nonneg D.threshold_pos.le (mul_nonneg (D.pos _) hy.le))

theorem P_pos : ∀ᵐ ξ ∂dx g, 0 < D.P ξ := by
  obtain ⟨p,hp⟩ := graph_values D.hg D.P_graph
  filter_upwards [hp.ae,dx_ae g] with ξ he hξ using (D.P_strict hp ξ hξ).trans_eq he

theorem paired_pos {u : U g} (hn : u ≠ 0) (hs : ∀ᵐ ξ ∂du g, 0 ≤ u ξ) :
    0 < ⟪u,D.first⟫_ℝ := by
  have h := D.pairing u D.first
  rw [D.leading D.first_top] at h
  exact h.symm ▸ mul_pos D.threshold_pos (D.weighted_input hs hn D.first_nonneg D.first_ne)

theorem axis {u : U g} (hu : D.threshold * D.moment (transfer D.hg u) = ‖u‖^2) :
    u = ⟪u,D.first⟫_ℝ • D.first := by
  let c := ⟪u,D.first⟫_ℝ
  let v := u - c • D.first
  have hv : ⟪v,D.first⟫_ℝ = 0 := by
    dsimp [v,c]
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,D.first_norm]
    ring
  have ht : D.threshold * D.moment (transfer D.hg v) = ‖v‖^2 := by
    have h := D.pairing v D.first
    rw [D.leading D.first_top,hv] at h
    rw [show u = v + c • D.first from (sub_add_cancel _ _).symm,map_add,map_smul,
      D.polarized,D.moment_smul,map_smul,real_inner_smul_right,norm_add_sq_real,real_inner_smul_right,
      hv,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,D.first_norm] at hu
    linarith only [hu,congrArg (c^2 * ·) D.first_top.2,congrArg (c * ·) h]
  suffices v = 0 from sub_eq_zero.mp this
  by_contra hn
  have hs : ∀ᵐ ξ ∂du g, 0 ≤ magnitude v ξ :=
    (magnitude_ae v).mono fun _ e => (abs_nonneg _).trans_eq e.symm
  have hh := D.paired_pos (u := magnitude v)
    (norm_pos_iff.mp ((norm_pos_iff.mpr hn).trans_eq (magnitude_norm v).symm)) hs
  rcases D.maximizer_sign ht with he|he <;> simp [he,hv] at hh

theorem orientation {u : U g} (hu : D.Principal u) : u = D.first ∨ u = -D.first := by
  have h := D.axis (u := u) (by rw [hu.2,hu.1,one_pow])
  have he := congrArg norm h
  rw [hu.1,norm_smul,D.first_norm,mul_one,Real.norm_eq_abs] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show ⟪u,D.first⟫_ℝ^2 = 1^2 by rw [← sq_abs,← he]) with h₁|h₁
  · left; simpa only [h₁,one_smul] using h
  right; simpa only [h₁,neg_smul,one_smul] using h

end Datum
end HeatSelection.Switch
