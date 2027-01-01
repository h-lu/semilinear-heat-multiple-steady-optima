module

public import HeatProof.TimeNorm

/-!
# Equicontinuity including the rough initial endpoint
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
variable {M : ℝ}

theorem Model.domain_dense (hp : Model P) :
    Dense {a : H g | ∃ h F, Dirichlet a h ∧ Reaction P a F} := by
  intro x
  refine closure_minimal ?_ isClosed_closure (poisson_dense hp.geometry x)
  rintro _ ⟨f,rfl⟩
  obtain ⟨w,hw,hl⟩ := mem_closure_iff_seq_limit.mp (lap_dense hp.geometry (-f))
  have hc := ((poisson hp.geometry).continuous.tendsto _).comp hl.neg
  rw [neg_neg] at hc
  refine mem_closure_iff_seq_limit.mpr ⟨_,fun n => ?_,hc⟩
  obtain ⟨p,hp',he'⟩ := hw n
  have hd := wall_dirichlet hp.geometry hp'
  simp only [Function.comp_apply,← he',hd.inverse hp.geometry]
  have hm : Continuous (wall g * p) := (wall_smooth g).continuous.mul hp'.continuous
  refine ⟨_,_,hd,show Reaction P (field (wall g * p) hm)
    (field (P.f ∘ (wall g * p)) (hp.smooth.continuous.comp hm)) from ?_⟩
  exact field_ae.trans (((field_ae (hf := hm)).fun_comp P.f).symm)

theorem RegularPath.domain_modulus (hy : RegularPath hp he T x W y)
    {h F : H g} (hd : Dirichlet x h) (hr : Reaction P x F)
    (hW : (∫ r, ‖W r‖ ^ 2 ∂dt 0 T) ≤ M) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dist (y s) (y t) ^ 2 ≤ dist s t * (2*ellipticEnergy P x h + M) := by
  apply hy.primitive.modulus hy.rate _ hs ht
  have h1 := hy.dissipation hW le_rfl hy.nonneg le_rfl
  rw [hy.initial] at h1
  linarith only [h1,envelope_nonneg hp he (y T),envelope_on_domain hp he hd hr]

theorem regular_modulus (hp : Model P) (x : H g) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ε : ℝ} {he : 0 < ε} {T : ℝ} {W y : Path g},
      RegularPath hp he T x W y → (∫ r, ‖W r‖ ^ 2 ∂dt 0 T) ≤ M →
      ∀ {s t}, s ∈ Icc 0 T → t ∈ Icc 0 T → dist s t < δ → dist (y s) (y t) < η := by
  obtain ⟨a,⟨h,F,hd,hr⟩,ha⟩ := Metric.mem_closure_iff.mp (hp.domain_dense x)
    (η/3) (by positivity)
  let C := max 1 (2*ellipticEnergy P a h + M)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(η/3)^2/C,by positivity,?_⟩
  intro ε he T W y hy hw s t hs ht hst
  obtain ⟨z,hz⟩ := regular_exists hp he hy.nonneg a hy.forcing
  have he' : dist (z s) (z t) < η/3 := by
    apply (sq_lt_sq₀ dist_nonneg (by positivity : (0:ℝ) ≤ η / 3)).mp
    apply lt_of_le_of_lt (hz.domain_modulus hd hr hw hs ht)
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) dist_nonneg).trans_lt
      ((lt_div_iff₀ hC).mp hst)
  apply (dist_triangle4 _ (z s) (z t) _).trans_lt
  rw [dist_comm (z t)]
  linarith only [hy.contract hz hs,hy.contract hz ht,he',ha]

end HeatSelection
