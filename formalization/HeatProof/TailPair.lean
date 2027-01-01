module

public import HeatProof.AdjointDecay

/-!
# Late bounds for both the state and the adjoint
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

theorem Triple.adjoint_decay (ht : Triple P a c b) (hp : Model P) (S : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ⦃L T C s t η : ℝ⦄ ⦃u : Input g⦄ ⦃y p : Path g⦄,
      NearSystem hp L T u y p S C → 0 ≤ s → s ≤ t → t ≤ T →
      (∀ r ∈ Icc s t, dist (y r) a ≤ η) →
      ‖p s-b‖^2 ≤ Real.exp (-(gap g)*(t-s)) * (S*‖ones g‖+‖b‖)^2 +
        (D*η)^2/gap g^2 := by
  have ha := ht.1.1.bound hp le_rfl
  obtain ⟨A,hA,hb⟩ := ht.2.1.bounded hp
  obtain ⟨D,hD,he⟩ :=
    hp.adjoint_energy (max S (smoothSize g (‖c‖/gap g) ‖c‖)) hA
  obtain ⟨w,hw,he'⟩ := ht.2.1
  refine ⟨D,hD,?_⟩
  intro L T C s t η u y p hm hs hst ht' hy
  obtain ⟨_,_,v,l,hd,hv⟩ := hm.adj
  have h₁ := (hd.sub (hw.frozen 0 T)).restrict hs ht'
  rw [sub_zero] at h₁
  have hh (r) (hr : r ∈ Icc s t) := hm.stateBound r (Icc_subset_Icc hs ht' hr)
  have h₂ := h₁.primitive.reverse_decay hst hp.geometry (M := D*η) (by
    filter_upwards [ae_mono (dt_mono hs ht') hv,h₁.2.2.2,dt_ae_closed s t] with r hr hd' hr'
    have h₃ := hy r hr'
    rw [dist_eq_norm] at h₃
    exact (he ((hh r hr').mono (le_max_left _ _)) (ha.mono (le_max_right _ _)) hb
      hr he' hd').trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hD)
        (norm_nonneg _)))
  exact h₂.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add_left (hm.adjBound _ ⟨hs.trans hst,ht'⟩).norm_le _)) 2) (Real.exp_pos _).le) _)

def tailBound (α L N μ k K C J : ℝ) :=
  Real.exp (α*(L+2*N))^2*((K*Real.exp (-μ*N))^2 +
    Real.exp (-k*N)*J^2 + (C*(K*Real.exp (-μ*N)))^2/k^2)

theorem Triple.tail_pair (ht : Triple P a c b) (hp : Model P) (S : ℝ) :
    ∃ D : ℝ, ∀ ⦃L T N C K μ α : ℝ⦄ ⦃u : Input g⦄ ⦃y p : Path g⦄,
      NearSystem hp L T u y p S C → 0 ≤ L → 0 ≤ N → L+3*N ≤ T → 0 ≤ α →
      (∀ r ∈ Icc (L+N) (L+3*N), dist (y r) a ≤ K * Real.exp (-μ*N)) →
      ∀ r ∈ Icc (L+N) (L+2*N), expPair α r (y r-a) (p r-b) ≤
        tailBound α L N μ (gap g) K D (S*‖ones g‖+‖b‖) := by
  obtain ⟨D,_,he⟩ := ht.adjoint_decay hp S
  refine ⟨D,?_⟩
  intro L T N C K μ α u y p hm hL hN ht' hα hy r hr
  have hr' : r ≤ L+3*N := by linarith only [hr.2,hN]
  have h := he hm ((add_nonneg hL hN).trans hr.1) hr' ht' (η := K*Real.exp (-μ*N))
    (fun t ht => hy t ⟨hr.1.trans ht.1,ht.2⟩)
  have h₁ := hy r ⟨hr.1,hr'⟩
  rw [dist_eq_norm] at h₁
  refine mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hα)) _) ?_
      (pairSq_nonneg _ _) (sq_nonneg _)
  rw [pairSq,add_assoc]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (h.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (by linarith only [hr.2] : N ≤ L+3*N-r) (neg_nonpos.mpr (gap_pos hp.geometry).le)))
      (sq_nonneg _)) _))

end HeatSelection
