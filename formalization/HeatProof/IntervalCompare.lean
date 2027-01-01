module

public import HeatProof.IntervalOrder

/-!
# Order and uniqueness for the exterior initial value equations
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}

theorem loss_mul {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ K) : -(x*y) ≤ K*loss y := by
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (loss_le y) hx).trans
    (mul_le_mul_of_nonneg_right hx' (loss_nonneg y))

theorem loss_eq {x : ℝ} (h : loss x ≤ 0) : 0 ≤ x :=
  neg_nonpos.mp ((loss_le x).trans h)

theorem Equation.compare (he : Equation a b u v f) (hu : 0 ≤ u a) (hv : 0 ≤ v a)
    (hq : ContinuousOn q (Icc a b))
    (hf : ∀ᵐ x ∂dt a b, 0 ≤ q x ∧ q x*u x ≤ f x) :
    ∀ t ∈ Icc a b, 0 ≤ u t ∧ 0 ≤ v t := by
  intro t ht
  have ha := ht.1.trans ht.2
  let F (x : ℝ) := loss (u x)+loss (v x)
  have hc : ContinuousOn F (Icc a b) :=
    (loss_cont (he.cont ha)).add (loss_cont (he.slope ha))
  have hF (x) (_ : x ∈ Icc a b) : 0 ≤ F x := add_nonneg (loss_nonneg _) (loss_nonneg _)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have h₁ := loss_estimate he.first hu hc hF zero_le_one (Eventually.of_forall fun x => by
    rw [one_mul];exact (loss_le _).trans (le_add_of_nonneg_left (loss_nonneg _)))
  have h₂ := loss_estimate he.second hv hc hF (abs_nonneg K) (by
    filter_upwards [hf,dt_ae_closed a b] with x hx hr
    have h := (le_abs_self (q x)).trans ((hK x hr).trans (le_abs_self K))
    exact (neg_le_neg hx.2).trans ((loss_mul hx.1 h).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (loss_nonneg _)) (abs_nonneg _))))
  have h₃ := gronwall_zero hc (add_nonneg zero_le_one (abs_nonneg K)) (fun r hr => by
    rw [add_mul];exact add_le_add (h₁ r hr) (h₂ r hr)) t ht
  exact ⟨loss_eq ((le_add_of_nonneg_right (loss_nonneg (v t))).trans h₃),
    loss_eq ((le_add_of_nonneg_left (loss_nonneg (u t))).trans h₃)⟩

theorem Equation.zero (he : Equation a b u v f) (hu : u a = 0) (hv : v a = 0)
    (hq : ContinuousOn q (Icc a b))
    (hf : ∀ᵐ x ∂dt a b, 0 ≤ q x ∧ q x*u x = f x) :
    ∀ t ∈ Icc a b, u t = 0 ∧ v t = 0 := by
  have h₁ := he.compare hu.ge hv.ge hq
    (hf.mono fun _ h => ⟨h.1,h.2.le⟩)
  have hn : Equation a b (fun x => -u x) (fun x => -v x) (fun x => -f x) :=
    ⟨he.first.neg,he.second.neg⟩
  have h₂ := hn.compare (by rw [hu];simp) (by rw [hv];simp) hq (by
    filter_upwards [hf] with x hx
    exact ⟨hx.1,by rw [mul_neg,hx.2]⟩)
  intro t ht
  exact ⟨le_antisymm (neg_nonneg.mp (h₂ t ht).1) (h₁ t ht).1,
    le_antisymm (neg_nonneg.mp (h₂ t ht).2) (h₁ t ht).2⟩

theorem Equation.double_integral (he : Equation a b u v f) (ha : a ≤ b) :
    u b = u a + (b-a)*v a + ∫ x, (b-x)*f x ∂dt a b := by
  have hi : Primitive a b (fun x => b-x) (fun _ => -1) :=
    Primitive.of_deriv_all continuous_const (fun x => (hasDerivAt_id' x).const_sub b) ha
  have h := hi.prod_change he.second ha
  simp only [neg_one_mul,integral_neg,sub_self,zero_mul] at h
  linarith only [h,he.first.change ha]

end HeatSelection.Cubic
