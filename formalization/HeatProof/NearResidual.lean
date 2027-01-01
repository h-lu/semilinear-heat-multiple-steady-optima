module

public import HeatProof.NearLag

/-!
# Linearization with the actual control gradient as an additive forcing
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T r μ η C δ R S K B L : ℝ}
    {y z p v q h l : Path g} {u : Input g} {w : Representative g} {c : U g}
    {D : Linearized P a b} {hp : Model P}
variable {N A J d ε τ U : ℝ} {F : Path g} {V : Input g}

variable {α κ : ℝ} {X Y G : Path g} {hg : Allowed g}

def forcedResidual (hg : Allowed g) (D : Linearized P a b) (κ T : ℝ)
    (y p v q h l G : Path g) :=
  ∀ᵐ t ∂dt 0 T, pairSq (forwardR hg D 0 (y t) (p t) (v t) (h t) - G t)
    (backwardR D 0 (y t) (p t) (q t) (l t)) ≤ κ^2*pairSq (y t) (p t)

theorem Triple.forced (ht : Triple P a c b) (hp : Model P) (D : Linearized P a b)
    (S : ℝ) (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃L T N C : ℝ⦄ ⦃u : Input g⦄ ⦃y p : Path g⦄,
      NearSystem hp L T u y p S C → N ≤ T →
      (∀ t ∈ Icc 0 N, BoundedBy (y t-a) δ) →
      ∃ v q h l : Path g, Derivatives 0 N (disp y a) v h ∧ Derivatives 0 N (disp p b) q l ∧
        forcedResidual hp.geometry D κ N (disp y a) (disp p b) v q h l
          (force hp.geometry (controlGradient hp.geometry u p)) := by
  have h₁ := ht.1.1.bound hp le_rfl
  obtain ⟨A,hA,h₂⟩ := ht.2.1.bounded hp
  obtain ⟨δ,hδ,h⟩ := hp.relative (max (smoothSize g (‖c‖/gap g) ‖c‖) S) hA hκ
  refine ⟨δ,hδ,?_⟩
  intro L T N C u y p hm hn hy
  obtain ⟨v,l,F,hv,_,he⟩ := hm.state
  obtain ⟨_,_,q,w,hq,hh⟩ := hm.adj
  obtain ⟨z,J,hz,hj,ha⟩ := (steady_iff_drift hp.geometry).mp ht.1.1
  obtain ⟨d,hd,hb⟩ := ht.2.1
  rw [ht.feedback hp,map_neg,← feedbackMap_apply] at ha
  have hs := (hv.sub (hz.frozen 0 T)).restrict le_rfl hn
  have hp' := (hq.sub (hd.frozen 0 T)).restrict le_rfl hn
  rw [sub_zero] at hs hp'
  refine ⟨_,_,_,_,hs,hp',?_⟩
  filter_upwards [ae_mono (dt_mono le_rfl hn) he,ae_mono (dt_mono le_rfl hn) hh,
    dt_ae_closed 0 N] with t hr hr' h'
  let G := force hp.geometry (controlGradient hp.geometry u p) t
  have hf : v t - G - l t + F t = -feedbackMap hp.geometry (p t) := by
    change v t - inject hp.geometry (u t + cut (du_le_dx hp.geometry) (p t)) - l t + F t = _
    rw [map_add,← feedbackMap_apply,show inject hp.geometry (u t) = _ from hr.2.symm]
    abel
  have hf' := forwardR_ae D hr.1 hj hf ha.symm
  have hx :
      forwardR hp.geometry D 0 (y t-a) (p t-b) (v t-G) (l t-z) =
      forwardR hp.geometry D 0 (y t-a) (p t-b) (v t) (l t-z) - G := by
    rw [forwardR,forwardR];abel
  rw [hx] at hf'
  exact h (h₁.mono (le_max_left _ _)) ((hm.stateBound t
    (Icc_subset_Icc_right hn h')).mono (le_max_right _ _)) h₂ (hy _ h') hf' (backwardR_ae D hr' hb)

theorem forcedResidual.scale (hr : forcedResidual hg D κ T y p v q h l G) (d : ℝ) :
    forcedResidual hg D κ T (d • y) (d • p) (d • v) (d • q) (d • h) (d • l) (d • G) := by
  filter_upwards [hr] with r he
  have h₁ := forwardR_smul hg D 0 (y r) (p r) (v r) (h r) d 0
  have h₂ := backwardR_smul D 0 (y r) (p r) (q r) (l r) d 0
  simp only [zero_smul,neg_zero,zero_add] at h₁ h₂
  simp only [Pi.smul_apply,h₁,h₂,← smul_sub,pairSq_smul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end HeatSelection
