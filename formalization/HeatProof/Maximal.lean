module

public import HeatProof.EllipticLimit

/-!
# Surjectivity and maximality of the actual semilinear Dirichlet graph

The only assumptions on the reaction are the standing model assumptions.
The estimates that survive the limit do not depend on any slope bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {a b f h F G : H g} {c : ℝ}

theorem Model.elliptic_solve (hp : Model P) (hc : 0 ≤ c) (f : H g) :
    ∃ a h F, Dirichlet a h ∧ Reaction P a F ∧ c • a + (F-h) = f ∧ ‖h‖ ≤ ‖f‖ := by
  let ψ := Interpolation.approx P.f
  choose K hl using Interpolation.approx_lip P.f
  have hz (k) : ψ k 0 = 0 := Interpolation.approx_zero _ _
  have hm (k) : Monotone (ψ k) := Interpolation.approx_mono hp.mono _
  choose u hu using fun n => lip_solve hp.geometry hc f (hm n) (hz n) (hl n)
  let h := fun n => c • u n + (hl n).compLp (hz n) (u n) - f
  have hb (n : ℕ) : ‖h n‖ ≤ ‖f‖ :=
    shifted_lap_bound hp.geometry hc (Interpolation.approx_smooth _ _) (hz n)
      (hm n) (hl n) (hu n) rfl
  obtain ⟨a,b,σ,hσ,ha,hw,hd,hb'⟩ := dirichlet_weak_subseq hp.geometry (h := h) hu hb
  have hf : WeakLimit (fun _ : ℕ => f) f := weak_of_strong tendsto_const_nhds
  have hF := (hw.add hf).sub ((weak_of_strong ha).smul c)
  have hr : Reaction P a (b+f-c • a) := by
    apply reaction_limit hp hσ.tendsto_atTop ha hF
    intro n
    change ∀ᵐ x ∂dx g, (h (σ n) + f - c • u (σ n)) x = ψ (σ n) (u (σ n) x)
    unfold h
    rw [sub_add_cancel,add_sub_cancel_left]
    exact (hl _).coeFn_compLp (hz _) _
  exact ⟨a,b,_,hd,hr,by abel,hb'⟩

theorem Model.solve_shifted (hp : Model P) (hc : 0 ≤ c) (f : H g) :
    ∃ a, Drift P a (f - c • a) := by
  obtain ⟨a,h,F,hd,hr,hf,_⟩ := hp.elliptic_solve hc f
  exact ⟨a,h,F,hd,hr,by rw [← hf]; abel⟩

theorem Model.solve_drift (hp : Model P) (f : H g) : ∃! a, Drift P a f := by
  obtain ⟨a,ha⟩ := hp.solve_shifted (le_refl 0) f
  rw [zero_smul,sub_zero] at ha
  exact ⟨a,ha,fun _ h => h.injective ha hp⟩

theorem Model.steady_exists (hp : Model P) (b : U g) : ∃! a, Steady P a b := by
  simp_rw [steady_iff_drift hp.geometry]
  exact hp.solve_drift _

theorem Model.laplacian_bound (hp : Model P) (hd : Dirichlet a h) (hr : Reaction P a F) :
    ‖h‖ ≤ ‖F-h‖ := by
  obtain ⟨v,b,q,hv,hq,he,hb⟩ := hp.elliptic_solve (le_refl 0) (F-h)
  rw [zero_smul,zero_add] at he
  have ha : Drift P a (F-h) := ⟨h,F,hd,hr,rfl⟩
  have he' : a = v := ha.injective ⟨b,q,hv,hq,he.symm⟩ hp
  subst v
  rwa [← hd.unique hv] at hb

theorem Drift.parts (ha : Drift P a f) (hp : Model P) :
    ∃ h F, Dirichlet a h ∧ Reaction P a F ∧ f = F-h ∧ ‖h‖ ≤ ‖f‖ ∧ ‖F‖ ≤ 2*‖f‖ := by
  obtain ⟨h,F,hd,hr,rfl⟩ := ha
  have hb := hp.laplacian_bound hd hr
  exact ⟨h,F,hd,hr,rfl,hb,by linarith only [hb,norm_le_norm_sub_add F h]⟩

theorem Drift.maximal (hp : Model P)
    (hm : ∀ z w, Drift P z w → 0 ≤ ⟪a-z,f-w⟫_ℝ) : Drift P a f := by
  obtain ⟨z,hz⟩ := hp.solve_shifted zero_le_one (f+a)
  rw [one_smul] at hz
  have he := hm _ _ hz
  rw [show f - (f+a-z) = -(a-z) by abel,inner_neg_right,real_inner_self_eq_norm_sq] at he
  have ha : a = z := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (neg_nonneg.mp he) (sq_nonneg _))))
  subst z
  rwa [add_sub_cancel_right] at hz

theorem Drift.strong_weak {u v : ℕ → H g} (hp : Model P)
    (hd : ∀ k, Drift P (u k) (v k)) (hu : Tendsto u atTop (𝓝 a)) (hv : WeakLimit v f)
    {R : ℝ} (hb : ∀ k, ‖v k‖ ≤ R) : Drift P a f := by
  choose h F hh hF he h1 h2 using fun k => (hd k).parts hp
  obtain ⟨b,σ,hσ,hw⟩ := weak_subseq (u := h) (R := R) (fun k => (h1 k).trans (hb k))
  have hd' := Dirichlet.weak_limit hp.geometry (fun n => hh (σ n)) (weak_of_strong
    (hu.comp hσ.tendsto_atTop)) hw
  have he' : v ∘ σ + h ∘ σ = F ∘ σ := by
    funext n
    simp only [Pi.add_apply,Function.comp_apply,he,sub_add_cancel]
  have hF' := (hv.subseq hσ).add hw
  rw [he'] at hF'
  exact ⟨b,f+b,hd',Reaction.limit hp (fun n => hF _) (hu.comp hσ.tendsto_atTop) hF',
    (add_sub_cancel_right _ _).symm⟩

end HeatSelection
