module

public import HeatProof.Cost

/-!
# Strong monotonicity of the controlled Dirichlet equation

The drift is the graph of the concrete spatial operator −Δ + f with its
reaction in L². The comparison estimate has the same constant for all data.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {a b h k F G : H g} {u v : U g}

/-- Reaction on its natural domain. -/
def Reaction (P : Problem g) (a F : H g) : Prop := ∀ᵐ x ∂dx g, F x = P.f (a x)

/-- The unbounded nonlinear graph in the state Hilbert space. -/
def Drift (P : Problem g) (a z : H g) : Prop :=
  ∃ h F, Dirichlet a h ∧ Reaction P a F ∧ z = F - h

theorem Reaction.unique (ha : Reaction P a F) (hb : Reaction P a G) : F = G :=
  Lp.ext (EventuallyEq.trans ha (EventuallyEq.symm hb))

theorem Reaction.zero (hp : Model P) : Reaction P 0 0 := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ hξ
  simp only [hξ, Pi.zero_apply, hp.f_zero]

theorem Reaction.monotone (hp : Model P) (ha : Reaction P a F) (hb : Reaction P b G) :
    0 ≤ ⟪a - b,F - G⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [ha,hb,Lp.coeFn_sub a b,Lp.coeFn_sub F G] with ξ ha' hb' hab hFG
  simp only [Pi.zero_apply,Real.inner_apply,hab,hFG,Pi.sub_apply,ha',hb']
  rcases le_total (b ξ) (a ξ) with h|h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hp.mono h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hp.mono h))

theorem Drift.iff_pointwise : Drift P a F ↔
    ∃ h, Dirichlet a h ∧ ∀ᵐ ξ ∂dx g, F ξ = -h ξ + P.f (a ξ) := by
  constructor
  · rintro ⟨z,f,hz,hf,rfl⟩
    refine ⟨z,hz,?_⟩
    filter_upwards [hf,Lp.coeFn_sub f z] with ξ hf' hfz
    rw [hfz,Pi.sub_apply,hf',sub_eq_add_neg,add_comm]
  · rintro ⟨z,hz,he⟩
    refine ⟨z,F+z,hz,?_,(add_sub_cancel_right F z).symm⟩
    filter_upwards [he,Lp.coeFn_add F z] with ξ ha' hfz
    rw [hfz,Pi.add_apply,ha']
    ring

theorem Drift.zero (hp : Model P) : Drift P 0 0 :=
  ⟨0,0,Dirichlet.zero g,Reaction.zero hp,(sub_zero _).symm⟩

theorem Drift.unique (ha : Drift P a F) (hb : Drift P a G) : F = G := by
  obtain ⟨h,f,hh,hf,rfl⟩ := ha
  obtain ⟨k,e,hk,he,rfl⟩ := hb
  rw [hh.unique hk,hf.unique he]

theorem Drift.monotone (ha : Drift P a F) (hb : Drift P b G) (hp : Model P) :
    gap g * ‖a-b‖ ^ 2 ≤ ⟪a-b,F-G⟫_ℝ := by
  obtain ⟨h,f,hh,hf,rfl⟩ := ha
  obtain ⟨k,e,hk,he,rfl⟩ := hb
  rw [sub_sub_sub_comm, inner_sub_right]
  linarith only [Reaction.monotone hp hf he,(hh.sub hk).energy hp.geometry]

theorem Drift.coercive (ha : Drift P a F) (hp : Model P) : gap g * ‖a‖ ^ 2 ≤ ⟪a,F⟫_ℝ := by
  simpa only [sub_zero] using ha.monotone (Drift.zero hp) hp

theorem Drift.stability (ha : Drift P a F) (hb : Drift P b G) (hp : Model P) :
    gap g * ‖a-b‖ ≤ ‖F-G‖ := by
  rcases (norm_nonneg (a-b)).eq_or_lt with hn|hn
  · rw [← hn, mul_zero]
    exact norm_nonneg _
  apply (mul_le_mul_iff_left₀ hn).mp
  calc
    _ = gap g * ‖a-b‖ ^ 2 := by ring
    _ ≤ ⟪a-b,F-G⟫_ℝ := ha.monotone hb hp
    _ ≤ ‖F-G‖ * ‖a-b‖ := by
      rw [mul_comm]
      exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem Drift.injective (ha : Drift P a F) (hb : Drift P b F) (hp : Model P) : a = b := by
  have he := ha.stability hb hp
  rw [sub_self,norm_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right he (gap_pos hp.geometry)))

theorem steady_iff_drift (hg : Allowed g) :
    Steady P a u ↔ Drift P a (inject hg u) := by
  rw [Drift.iff_pointwise]
  constructor
  · rintro ⟨z,hz,he⟩
    refine ⟨z,hz,?_⟩
    filter_upwards [he,inject_ae hg u] with ξ hξ hx
    exact hx.trans hξ.symm
  · rintro ⟨z,hz,he⟩
    refine ⟨z,hz,?_⟩
    filter_upwards [he,inject_ae hg u] with ξ hξ hx
    exact hξ.symm.trans hx

theorem Steady.zero (h : Model P) : Steady P 0 0 := by
  rw [steady_iff_drift h.geometry, map_zero]
  exact Drift.zero h

theorem Steady.input_unique (hu : Steady P a u) (hv : Steady P a v) (hg : Allowed g) :
    u = v :=
  (inject hg).injective (((steady_iff_drift hg).mp hu).unique ((steady_iff_drift hg).mp hv))

theorem Steady.state_unique (hu : Steady P a u) (hv : Steady P b u) (hp : Model P) : a = b :=
  ((steady_iff_drift hp.geometry).mp hu).injective ((steady_iff_drift hp.geometry).mp hv) hp

theorem Steady.stability (hu : Steady P a u) (hv : Steady P b v) (hp : Model P) :
    gap g * ‖a-b‖ ≤ ‖u-v‖ := by
  have h := ((steady_iff_drift hp.geometry).mp hu).stability
    ((steady_iff_drift hp.geometry).mp hv) hp
  rwa [← map_sub, LinearIsometry.norm_map] at h

theorem SteadyAdjoint.unique {p q : H g} (hp : SteadyAdjoint P a p)
    (hq : SteadyAdjoint P a q) (h : Model P) : p = q := by
  obtain ⟨u,hu,hp'⟩ := hp
  obtain ⟨v,hv,hq'⟩ := hq
  have hi : 0 ≤ ⟪p-q,u-v⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hp',hq',Lp.coeFn_sub p q,Lp.coeFn_sub u v] with x h1 h2 h3 h4
    simp only [Pi.zero_apply,Real.inner_apply,h3,h4,Pi.sub_apply]
    have e : u x - v x = deriv P.f (a x) * (p x - q x) := by linarith only [h1,h2]
    rw [e, mul_left_comm, ← sq]
    exact mul_nonneg h.mono.deriv_nonneg (sq_nonneg _)
  have hle := (hu.sub hv).energy h.geometry
  have h0 := nonpos_of_mul_nonpos_right (hle.trans (neg_nonpos.mpr hi)) (gap_pos h.geometry)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))

end HeatSelection
