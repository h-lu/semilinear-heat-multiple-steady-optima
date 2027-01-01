module

public import HeatProof.Dilation

/-!
# The admissible competitor obtained by stretching a control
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

/-- Equation for the actual competitor pulled back to the old time interval. -/
structure Stretched (hp : Model P) (d T : ℝ) (x : H g) (u : Input g) (z : Path g) : Prop where
  continuous : ContinuousOn z (Icc 0 T)
  initial : z 0 = x
  strong : ∀ s, 0 < s → s < T → ∃ v h G : Path g,
    Derivatives s T z v h ∧ MemLp G 2 (dt s T) ∧ ∀ᵐ t ∂dt s T,
      Reaction P (z t) (G t) ∧ v t = d • (force hp.geometry u t + h t - G t)

theorem Model.stretch (hp : Model P) (hd : 0 < d) (ht : 0 ≤ T)
    (hu : MemLp u 2 (dt 0 T)) (hm : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) (hM : 0 ≤ M)
    (hx : BoundedBy x R) (hR : 0 ≤ R) :
    ∃ z, Stretched hp d T x u z ∧
      (∀ r ∈ Icc 0 T, BoundedBy (z r) (stateCap g R (R * ‖ones g‖) M)) ∧
      value P (d*T) x ≤ d * cost P T u z := by
  let U := dilate d⁻¹ u
  have hU : MemLp U 2 (dt 0 (d*T)) := dilate_mem (inv_pos.mpr hd)
    (by rwa [mul_zero,inv_mul_cancel_left₀ hd.ne'])
  have hB : ∀ᵐ r ∂dt 0 (d*T), ‖U r‖ ≤ M :=
    dilate_ae (inv_pos.mpr hd) (Q := fun r => ‖u r‖ ≤ M)
      (by rwa [mul_zero,inv_mul_cancel_left₀ hd.ne'])
  have hE (r : ℝ) : U (d*r) = u r := congrArg u (inv_mul_cancel_left₀ hd.ne' _)
  obtain ⟨Y,hY,_⟩ := hp.heat_exists (mul_nonneg hd.le ht) x hU
  refine ⟨dilate d Y,⟨dilate_cont hd (by rw [mul_zero];exact hY.2.2.1),
    (dilate_start _ _).trans hY.2.2.2.1,?_⟩,?_,(hY.value_le hp).trans_eq ?_⟩
  · intro s hs hsT
    obtain ⟨V,L,G,hV,hG,h⟩ := hY.balance hp.geometry (mul_pos hd hs)
      (mul_lt_mul_of_pos_left hsT hd) le_rfl
    refine ⟨d • dilate d V,dilate d L,dilate d G,hV.dilate hd,dilate_mem hd hG,?_⟩
    filter_upwards [dilate_ae hd h] with r hr
    refine ⟨hr.1,?_⟩
    have he := hr.2
    simp only [force,hE] at he
    simp only [dilate,Pi.smul_apply,force,← he]
    congr 1
    abel
  · exact fun r hr => hY.bounded hp hx.norm_le hx hR hB hM _
      ⟨mul_nonneg hd.le hr.1,mul_le_mul_of_nonneg_left hr.2 hd.le⟩
  have he := dilate_integral hd ht (fun r => running P (Y r) (U r))
  simp only [mul_zero,hE,smul_eq_mul] at he
  exact he.symm

theorem Model.track_integrable (hp : Model P) (hu : MemLp u 2 (dt 0 T))
    (hc : ContinuousOn z (Icc 0 T)) :
    Integrable (fun t => running P (z t) (u t)) (dt 0 T) := by
  simp_rw [hp.running_eq]
  apply ((norm_sq_integrable hu).div_const _).add
  apply Integrable.const_mul
  exact (((observe g).continuous.comp_continuousOn hc).sub continuousOn_const
    |>.norm.pow 2).integrableOn_Icc

end HeatSelection
