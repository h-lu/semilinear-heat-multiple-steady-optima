module

public import HeatProof.WaveEnergy

/-!
# Ascoli compactness on the fixed spatial segment
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {n m : ℕ} {ψ φ : ℝ → ℝ}
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}
variable {A B Z H₁ H₂ J : H (segment r R)} {F G I : U (segment r R)}
    {P : Problem (segment r R)} {hp : Model P}
    {D : Linearized (κ.problem R r β θ M η) A B}
variable {x Q : ℝ → ℝ}
variable {ρ e σ' τ : ℕ → ℝ} {σ ι : ℕ → ℕ} {U₁ U₂ V₁ V₂ : ℕ → ℝ → ℝ}

structure ControlBound (R C : ℝ) (u : ℝ → ℝ) : Prop where
  cont : ContinuousOn u (Icc (-R) R)
  sup : ∀ t ∈ Icc (-R) R, |u t| ≤ 2*R*C
  modulus : ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R, dist (u s) (u t)^2 ≤ dist s t*(2*R*C^2)

theorem Line.bounded (he : Line F u v f) (hc : 0 ≤ C)
    (hK : grad R v ≤ 2*R*C^2) : ControlBound R C u :=
  ⟨he.continuous,fun _ ht => he.bound hc hK ht,fun _ hs _ ht => he.modulus hK hs ht⟩

theorem ControlBound.mono (hb : ControlBound R C u) (hR : 0 < R) (hc : 0 ≤ C) (h : C ≤ K) :
    ControlBound R K u := by
  refine ⟨hb.cont,fun t ht => (hb.sup _ ht).trans (by gcongr),fun s hs t ht =>
    (hb.modulus _ hs _ ht).trans ?_⟩
  gcongr

theorem Wave.fields (he : Wave G I ν Q x y v w) (hc : amount G+amount I ≤ C) :
    ControlBound R C x ∧ ControlBound R C y := by
  have hn := add_nonneg (amount_nonneg G) (amount_nonneg I)
  exact ⟨(he.real.bounded hn ((le_add_of_nonneg_right (grad_nonneg R w)).trans
    he.gradient)).mono he.real.positive hn hc,
    (he.imag.bounded hn ((le_add_of_nonneg_left (grad_nonneg R v)).trans
    he.gradient)).mono he.real.positive hn hc⟩

theorem ControlBound.subseq (hR : 0 < R) (h : ∀ n, ControlBound R C (U₁ n)) :
    ∃ u, ContinuousOn u (Icc (-R) R) ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ t ∈ Icc (-R) R, Tendsto (fun n => U₁ (σ n) t) atTop (𝓝 (u t)) := by
  let F : ℕ → C(Icc (-R) R,ℝ) := fun n => ⟨_,(h n).cont.domRestrict⟩
  have ha := neg_le_self hR.le
  have he : UniformEquicontinuous (fun n => ⇑(F n)) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    refine ⟨ε^2/(2*R*C^2+1),by positivity,?_⟩
    intro s t hst n
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    exact ((h n).modulus _ s.property _ t.property).trans_lt
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans_lt
        ((lt_div_iff₀ (by positivity : 0 < 2*R*C^2+1)).mp hst))
  obtain ⟨z,σ,hσ,hz⟩ := ascoli_subseq F he (fun t =>
    ⟨Icc (-(2*R*C)) (2*R*C),isCompact_Icc,fun n => abs_le.mp ((h n).sup _ t.property)⟩)
  refine ⟨IccExtend ha z,(z.continuous.comp continuous_projIcc).continuousOn,σ,hσ,?_⟩
  intro t ht
  rw [IccExtend_of_mem ha z ht]
  exact (ContinuousMap.tendsto_iff_tendstoUniformly.mp hz).tendsto_at ⟨t,ht⟩

end HeatSelection.Cubic
