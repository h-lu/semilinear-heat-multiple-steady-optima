module

public import HeatProof.ShiftedHamiltonian

/-!
# Differentiating the reaction along a bounded spatial direction
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral Local
namespace Datum.Params
variable {D : Datum g} (p : Params D) {a δ : ℝ} {d : Decay D} {X Y : E g}


theorem shape_line {u v : H g} {M : ℝ} (hv : BoundedBy v M) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Shape (u+s • v)) (multSlope (u+t • v) v) t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun r => M*‖v‖*‖r-t‖) (𝓝 t) (𝓝 0) := by
    simpa only [id_eq,sub_self,norm_zero,mul_zero] using
      ((tendsto_id.sub (tendsto_const_nhds (x := t))).norm.const_mul (M*‖v‖) :
        Tendsto _ (𝓝 t) _)
  filter_upwards [ht.eventually_lt_const hc] with s hs
  have he : u+s • v-(u+t • v) = (s-t) • v := by rw [add_sub_add_left_eq_sub,sub_smul]
  have hh := curved.error (u := u+s • v) (v := u+t • v) (he.symm ▸ scale_bounded hv (s-t))
  rw [he,map_smul,norm_smul,curved_field,curved_field,curved_op] at hh
  apply hh.trans
  exact (le_of_eq (by ring : 1*(‖s-t‖*M)*(‖s-t‖*‖v‖) = M*‖v‖*‖s-t‖*‖s-t‖)).trans
    (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))

theorem bump_slope (D : Datum g) (u : H g) : multSlope u (bump D.test) = D.mulN (Slope u) := by
  apply Lp.ext
  filter_upwards [multSlope_ae u (bump D.test),bump_eq D.test,
    D.mulN_ae (Slope u),Slope_ae u] with ξ h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_comm]

theorem on_segment {u v : H g} (hu : BoundedBy u a) (hv : BoundedBy v a)
    {t : ℝ} (ht : t ∈ Icc 0 1) : BoundedBy (u+t • (v-u)) a := by
  filter_upwards [hu,hv,Lp.coeFn_smul t (v-u),Lp.coeFn_sub v u,Lp.coeFn_add u (t • (v-u))]
    with ξ h₁ h₂ h₃ h₄ h₅
  rw [h₅,Pi.add_apply,h₃,Pi.smul_apply,h₄,Pi.sub_apply,smul_eq_mul,
    show u ξ+t*(v ξ-u ξ) = (1-t)*u ξ+t*v ξ by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left h₂ ht.1]

theorem bounded_segment (hx : PairBound X a) (hy : PairBound Y a)
    {t : ℝ} (ht : t ∈ Icc 0 1) : PairBound (X+t • (Y-X)) a :=
  ⟨on_segment hx.1 hy.1 ht,on_segment hx.2 hy.2 ht⟩

theorem line_deriv {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] (u v : U) (t : ℝ) :
    HasDerivAt (fun r : ℝ => u+r • v) v t := by
  simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add u)

theorem form_line {T : Op g} (hT : Diagonal T) (u v : H g) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ⟪u+r • v,T (u+r • v)⟫_ℝ) (2*⟪T (u+t • v),v⟫_ℝ) t := by
  have hh := line_deriv u v t
  have he := HasDerivAt.inner ℝ hh (T.hasFDerivAt.comp_hasDerivAt t hh)
  simp only [Function.comp_apply,real_inner_comm (T _) v,← hT.symm _ v,two_mul] at he ⊢
  exact he

end Datum.Params
end HeatSelection.Switch
