module

public import HeatProof.QuadraticResidual

/-!
# Differentiability and Lipschitz derivative of the invariant graph
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}

namespace Sheet
variable {d : Decay D} {δ L : ℝ} (P : Sheet d δ L) {x y : Phase}

namespace Jet
variable {P} {A : ℝ} (j : Jet P A) {u v : Phase}


theorem of_quadratic {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : U → V} {T : U →L[ℝ] V} {x : U}
    (h : ∀ y, ‖F y-F x-T (y-x)‖ ≤ R*‖y-x‖*‖y-x‖) : HasFDerivAt F T x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have ht := ((show Tendsto (fun z => z) (𝓝 x) (𝓝 x) from tendsto_id).sub (tendsto_const_nhds (x := x))).norm.const_mul R
  rw [sub_self,norm_zero,mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hc] with y hy
  exact (h y).trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))

theorem derivative (x : Phase) : HasFDerivAt P.lift (j.tangent x) x := of_quadratic (j.error x)

theorem tangent_diff (x y v : Phase) :
    ‖j.tangent y v-j.tangent x v‖ ≤ coeff2 d δ*A*‖y-x‖*‖v‖ := by
  have h := j.linearized y v
  have k := j.linearized x v
  apply j.quadratic (h.arc.sub k.arc) (h.growth.sub k.growth) _ (j.estimate x v)
  · intro t
    let M := j.J (P.path y t)
    let N := j.J (P.path x t)
    let U := j.variation y v t
    let V := j.variation x v t
    have he : M U-N V = M (U-V)+(M-N) V := by rw [map_sub,sub_apply];abel
    change ‖M U-N V‖ ≤ _
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (j.apply_bound _ _) (((M-N).le_opNorm V).trans
      (mul_le_mul_of_nonneg_right (j.change (P.path_sup y x t)) (norm_nonneg _))))
  · rw [Pi.sub_apply,map_sub,h.coord,k.coord,sub_self]

theorem tangent_lip (x y : Phase) :
    ‖j.tangent y-j.tangent x‖ ≤ coeff2 d δ*A*‖y-x‖ :=
  (j.tangent y-j.tangent x).opNorm_le_bound (mul_nonneg (mul_nonneg (coeff2_nn (P := P))
    j.nonneg) (norm_nonneg _)) (j.tangent_diff x y)

theorem tangent_cont : Continuous j.tangent := by
  apply LipschitzWith.continuous (K := ⟨coeff2 d δ*A,mul_nonneg (coeff2_nn (P := P)) j.nonneg⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact j.tangent_lip y x

theorem field_deriv (x : Phase) :
    HasFDerivAt (P.field ∘ P.lift) ((j.J (P.lift x)).comp (j.tangent x)) x := by
  apply of_quadratic (R := A*smoothFactor d δ*(2*d.coeff δ)+L*(coeff2 d δ*A))
  intro y
  have h₁ := j.remain (P.lift_sup y x)
  have h₂ := j.apply_bound (P.lift x) (P.lift y-P.lift x-j.tangent x (y-x))
  rw [map_sub] at h₂
  have hh := (norm_sub_le_norm_sub_add_norm_sub (P.field (P.lift y)-P.field (P.lift x))
    (j.J (P.lift x) (P.lift y-P.lift x)) (j.J (P.lift x) (j.tangent x (y-x)))).trans
    (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (P.lift_bound y x)
      (mul_nonneg j.nonneg (mul_nonneg (smooth_nn (P := P)) (norm_nonneg _)))))
      (h₂.trans (mul_le_mul_of_nonneg_left (j.error x y) P.nonneg)))
  exact hh.trans (le_of_eq (by ring))

end Jet

end Sheet

end Spectral
end HeatSelection.Switch
