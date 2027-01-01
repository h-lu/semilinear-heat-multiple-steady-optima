module

public import HeatProof.Reduced

/-!
# The elliptic energy along an arc in the whole set of optimal steady states

A support plane and the bound on the stationary inputs give the chain rule
without choosing a time-measurable family of optimizers.

-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

def spatialEnergy (P : Problem g) (x : H g) :=
  ellipticEnergy P x (Classical.epsilon (Dirichlet x))

theorem Dirichlet.spatialEnergy_eq {h : H g} (hx : Dirichlet x h) (P : Problem g) :
    spatialEnergy P x = ellipticEnergy P x h := by
  unfold spatialEnergy
  rw [(Classical.epsilon_spec (show ∃ k, Dirichlet x k from ⟨_,hx⟩)).unique hx]

theorem Drift.support {f w : H g} (hx : Drift P x f) (hc : Drift P c w) (hp : Model P) :
    spatialEnergy P x + ⟪f,c-x⟫_ℝ ≤ spatialEnergy P c := by
  obtain ⟨h,F,hh,hF,rfl⟩ := hx
  obtain ⟨k,G,hk,hG,rfl⟩ := hc
  rw [hh.spatialEnergy_eq,hk.spatialEnergy_eq]
  exact elliptic_support hp hh hF hk hG

theorem Model.well_drift (hp : Model P) (hx : x ∈ wells P) :
    ∃ b : U g, Drift P x (inject hp.geometry b) ∧ running P x b = m P ∧
      ‖inject hp.geometry b‖ ≤ Real.sqrt (2*m P) := by
  obtain ⟨w,hw⟩ := mem_wells_iff.mp hx
  obtain ⟨hs,he⟩ := (mem_optima_iff hp).mp hw
  refine ⟨w,(steady_iff_drift hp.geometry).mp hs,he,?_⟩
  rw [LinearIsometry.norm_map]
  exact Real.le_sqrt_of_sq_le ((div_le_iff₀' two_pos).mp ((hp.running_effort _ _).trans he.le))

theorem Model.well_energy_lip (hp : Model P) :
    LipschitzOnWith ⟨Real.sqrt (2*m P),Real.sqrt_nonneg _⟩ (spatialEnergy P) (wells P) := by
  have hi {a b : H g} (ha : a ∈ wells P) (hb : b ∈ wells P) :
      spatialEnergy P a - spatialEnergy P b ≤ Real.sqrt (2*m P)*dist a b := by
    obtain ⟨u,hu,_,hle⟩ := hp.well_drift ha
    obtain ⟨v,hv,_⟩ := hp.well_drift hb
    have h := hu.support hv hp
    rw [← neg_sub a b,inner_neg_right] at h
    apply le_trans (b := ⟪inject hp.geometry u,a-b⟫_ℝ) (by linarith only [h])
    rw [dist_eq_norm]
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨hi ha hb,by rw [dist_comm]; exact hi hb ha⟩

theorem Primitive.well_chain {w : Path g} (hy : Primitive s T y w) (hp : Model P)
    (hs : s ≤ T) (hm : MapsTo y (Icc s T) (wells P)) :
    AbsolutelyContinuousOnInterval (spatialEnergy P ∘ y) s T ∧
    ∀ᵐ t ∂dt s T, ∀ f, Drift P (y t) f →
      deriv (spatialEnergy P ∘ y) t = ⟪f,w t⟫_ℝ := by
  have hc := hp.well_energy_lip.comp_absolutelyContinuousOnInterval
    (show MapsTo y (uIcc s T) (wells P) by rwa [uIcc_of_le hs]) (hy.ac hs)
  refine ⟨hc,?_⟩
  filter_upwards [dt_ae s T,hy.hasDeriv hs,
    ae_mono (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Icc s T))
      hc.ae_differentiableAt] with r hr hw hh f hf
  have hd := (hh (mem_uIcc_of_le hr.1.le hr.2.le)).hasDerivAt
  have hmin : IsLocalMin (fun t => (spatialEnergy P ∘ y) t - ⟪f,y t⟫_ℝ) r := by
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with t ht
    obtain ⟨b,hb,_⟩ := hp.well_drift (hm ht)
    have h := hf.support hb hp
    rw [inner_sub_right] at h
    simp only [Function.comp_apply]
    linarith only [h]
  have h := hmin.hasDerivAt_eq_zero (hd.sub (HasDerivAt.inner ℝ (hasDerivAt_const r f) hw))
  simpa only [inner_zero_left,add_zero,sub_eq_zero] using h

end HeatSelection
