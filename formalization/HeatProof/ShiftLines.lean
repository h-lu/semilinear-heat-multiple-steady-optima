module

public import HeatProof.TraceSeparation

/-!
# Intermediate entries along segments in the initial ball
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
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}


variable {C : ℝ} {f l : H g}

theorem Gap.segment (hu : Gap C r f u) (hv : Gap C s f v) (ht : t ∈ Icc (0:ℝ) 1) :
    Gap C ((1-t)*r+t*s) f (u+t • (v-u)) := by
  filter_upwards [hu,hv,Lp.coeFn_smul t (v-u),Lp.coeFn_sub v u,
    Lp.coeFn_add u (t • (v-u))] with ξ ha hb h₁ h₂ h₃
  rw [h₃,Pi.add_apply,h₁,Pi.smul_apply,smul_eq_mul,h₂,Pi.sub_apply,
    show f ξ-(u ξ+t*(v ξ-u ξ)) = (1-t)*(f ξ-u ξ)+t*(f ξ-v ξ) by ring]
  have hh := sub_nonneg.mpr ht.2
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left ha.1 hh)
    (mul_le_mul_of_nonneg_left hb.1 ht.1),?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left ha.2 hh)
    (mul_le_mul_of_nonneg_left hb.2 ht.1)).trans_eq (by ring)

theorem Gap.chain (hu : Gap C r u v) (hv : Gap C s v f) : Gap C (r+s) u f := by
  filter_upwards [hu,hv] with ξ ha hb
  rw [← sub_add_sub_cancel (u ξ) (v ξ) (f ξ),mul_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem Gap.scale (hu : Gap C r u 0) (ht : 0 ≤ t) : Gap C (t*r) (t • u) 0 := by
  filter_upwards [hu,Lp.coeFn_zero ℝ 2 (dx g),Lp.coeFn_smul t u] with ξ ha hz he
  rw [hz,Pi.zero_apply,sub_zero] at ha
  rw [hz,Pi.zero_apply,sub_zero,he,Pi.smul_apply,smul_eq_mul,mul_left_comm C t]
  exact ⟨mul_le_mul_of_nonneg_left ha.1 ht,mul_le_mul_of_nonneg_left ha.2 ht⟩

namespace Prepared
variable {P} (h : P.Prepared w)

theorem sigma_cont : ContinuousOn h.sigma {u | BoundedBy u K} := by
  apply (LipschitzOnWith.of_dist_le_mul (K := ⟨lip P,(lip_pos P).le⟩) _).continuousOn
  intro u hu v hv
  rw [Real.dist_eq,dist_eq_norm]
  exact h.sigma_bound hu hv

theorem intermediate (hu : BoundedBy u K) (hv : BoundedBy v K)
    (hx : h.sigma u ≤ c) (hy : c ≤ h.sigma v) :
    ∃ t ∈ Icc (0:ℝ) 1, h.sigma (u+t • (v-u)) = c := by
  have he : ContinuousOn (fun t : ℝ => h.sigma (u+t • (v-u))) (Icc 0 1) :=
    h.sigma_cont.comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
      (fun _ ht => Params.on_segment hu hv ht)
  apply intermediate_value_Icc zero_le_one he
  simpa only [zero_smul,add_zero,one_smul,add_sub_cancel,add_sub_cancel_right,
    add_sub_cancel_left,mem_Icc] using And.intro hx hy

theorem sigma_zero : h.sigma 0 = 0 := by rw [sigma,h.trace_zero];rfl

theorem sigma_site (hu : BoundedBy w.a K) : h.sigma w.a = -w.d :=
  congrArg Prod.fst (h.trace_site true hu)

end Prepared

end Settings

end Datum
end HeatSelection.Switch
