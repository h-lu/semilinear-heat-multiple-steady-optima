module

public import HeatProof.Volterra

/-!
# Yosida trajectories and the energy identity
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {ε s t T : ℝ} {hp : Model P} {he : 0 < ε}
    {x a : H g} {W y z : Path g}

def velocity (hp : Model P) (he : 0 < ε) (W y : Path g) := W - yosida hp he ∘ y

structure RegularPath (hp : Model P) (he : 0 < ε) (T : ℝ) (x : H g) (W y : Path g) : Prop where
  nonneg : 0 ≤ T
  forcing : MemLp W 2 (dt 0 T)
  initial : y 0 = x
  rate : MemLp (velocity hp he W y) 2 (dt 0 T)
  primitive : Primitive 0 T y (velocity hp he W y)

theorem regular_exists (hp : Model P) (he : 0 < ε) (hT : 0 ≤ T) (x : H g)
    (hW : MemLp W 2 (dt 0 T)) : ∃ y, RegularPath hp he T x W y := by
  obtain ⟨y,_,hx,hv,hy⟩ := Volterra.solve hT x (yosida_lipschitz hp he) hW
  exact ⟨y,hT,hW,hx,hv,hy⟩

theorem Primitive.energy_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Y V : ℝ → E} {b : ℝ → ℝ} (hy : Primitive s t Y V) (hst : s ≤ t)
    (hb : Integrable b (dt s t)) (hle : ∀ᵐ r ∂dt s t, 2 * ⟪Y r,V r⟫_ℝ ≤ b r) :
    ‖Y t‖ ^ 2 - ‖Y s‖ ^ 2 ≤ ∫ r, b r ∂dt s t := by
  simpa only [zero_mul,Real.exp_zero,one_mul] using
    hy.weighted_bound (k := 0) hst hb (by simpa only [zero_mul,zero_add] using hle)

namespace RegularPath

theorem continuous (hy : RegularPath hp he T x W y) : ContinuousOn y (Icc 0 T) :=
  hy.primitive.continuous hy.nonneg

theorem drift_mem (hy : RegularPath hp he T x W y) : MemLp (yosida hp he ∘ y) 2 (dt 0 T) :=
  dt_memLp ((yosida_lipschitz hp he).continuous.comp_continuousOn hy.continuous) _

theorem contract (hy : RegularPath hp he T x W y) (hz : RegularPath hp he T a W z)
    (ht : t ∈ Icc 0 T) : dist (y t) (z t) ≤ dist x a := by
  have hv := (hy.primitive.sub hz.primitive).restrict (le_refl 0) ht.2
  have hb : ∀ᵐ r ∂dt 0 t, 2 * ⟪(y-z) r,(velocity hp he W y - velocity hp he W z) r⟫_ℝ ≤ 0 := by
    refine Eventually.of_forall fun r => ?_
    simp only [velocity,Pi.sub_apply,Function.comp_apply,sub_sub_sub_cancel_left]
    rw [← neg_sub (yosida hp he (y r)),inner_neg_right]
    linarith only [yosida_mono hp he (y r) (z r)]
  have h := hv.energy_bound ht.1 (integrable_const (0:ℝ)) hb
  rw [integral_zero,sub_nonpos] at h
  simp only [Pi.sub_apply,hy.initial,hz.initial] at h
  rw [dist_eq_norm,dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem identity (hy : RegularPath hp he T x W y) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    2 * envelope hp he (y t) + (∫ r, ‖velocity hp he W y r‖ ^ 2 ∂dt s t) +
      (∫ r, ‖yosida hp he (y r)‖ ^ 2 ∂dt s t) =
    2 * envelope hp he (y s) + (∫ r, ‖W r‖ ^ 2 ∂dt s t) := by
  let A := yosida hp he ∘ y
  let v := velocity hp he W y
  have hd := dt_mono hs ht
  have hv : Integrable (fun r => ‖v r‖ ^ 2) (dt s t) := (norm_sq_integrable hy.rate).mono_measure hd
  have ha : Integrable (fun r => ‖A r‖ ^ 2) (dt s t) :=
    (norm_sq_integrable hy.drift_mem).mono_measure hd
  have hc := hy.primitive.restrict hs ht
  have hi : Integrable (fun r => ⟪A r,v r⟫_ℝ) (dt s t) :=
    ((dt_integrable_iff hst).mpr
      (hc.envelope_ac hst hp he).intervalIntegrable_deriv).congr (hc.envelope_deriv hst hp he)
  have hw (r) : ‖W r‖^2 = ‖A r‖^2 + 2*⟪A r,v r⟫_ℝ + ‖v r‖^2 := by
    rw [← norm_add_sq_real,show A r + v r = W r from add_sub_cancel _ _]
  have hA : (∫ r, ⟪A r,v r⟫_ℝ ∂dt s t) = _ := hc.envelope_chain hst hp he
  have haj : Integrable (fun r => ‖A r‖ ^ 2 + 2*⟪A r,v r⟫_ℝ) (dt s t) := ha.add (hi.const_mul 2)
  simp_rw [hw]
  rw [integral_add haj hv,integral_add ha (hi.const_mul 2),
    integral_const_mul,hA]
  change 2 * envelope hp he (y t) + (∫ r, ‖v r‖^2 ∂dt s t) + (∫ r, ‖A r‖^2 ∂dt s t) = _
  ring

end RegularPath
end HeatSelection
