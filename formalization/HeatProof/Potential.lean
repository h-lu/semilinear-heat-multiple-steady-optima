module

public import HeatProof.Resolvent

/-!
# The convex energy of the original equation

Its value at a graph point uses the actual Laplacian and the integral of
the scalar primitive. Finiteness follows from the L² reaction on that graph.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {a b F G h k : H g}

def potential (P : Problem g) (s : ℝ) : ℝ := ∫ r in 0..s, P.f r

theorem Model.potential_continuous (hp : Model P) : Continuous (potential P) := by
  have h := hp.smooth.continuous
  exact continuous_iff_continuousAt.mpr fun x =>
    (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt

theorem Model.potential_support (hp : Model P) (x y : ℝ) :
    (y-x) * P.f x ≤ potential P y - potential P x := by
  have h := hp.smooth.continuous
  rw [potential,potential,intervalIntegral.integral_interval_sub_left
    (h.intervalIntegrable 0 y) (h.intervalIntegrable 0 x)]
  rcases le_total x y with hxy|hxy
  · have he := intervalIntegral.integral_mono_on hxy
      (continuous_const (y := P.f x) |>.intervalIntegrable _ _)
      (h.intervalIntegrable (μ := volume) _ _) fun z hz => hp.mono hz.1
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using he
  · have he := intervalIntegral.integral_mono_on hxy
      (h.intervalIntegrable (μ := volume) _ _)
      (continuous_const (y := P.f x) |>.intervalIntegrable _ _) fun z hz => hp.mono hz.2
    rw [intervalIntegral.integral_const,smul_eq_mul] at he
    rw [intervalIntegral.integral_symm]
    linarith only [he]

theorem Model.potential_nonneg (hp : Model P) (x : ℝ) : 0 ≤ potential P x := by
  simpa only [hp.f_zero,mul_zero,show potential P 0 = 0 by simp [potential],
    sub_zero] using hp.potential_support 0 x

theorem Model.potential_le (hp : Model P) (x : ℝ) : potential P x ≤ x * P.f x := by
  have h := hp.potential_support x 0
  rw [show potential P 0 = 0 by simp [potential]] at h
  linarith only [h]

theorem Reaction.potential_integrable (ha : Reaction P a F) (hp : Model P) :
    Integrable (fun x => potential P (a x)) (dx g) := by
  apply (L2.integrable_inner (𝕜 := ℝ) F a).mono'
    (hp.potential_continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable a))
  filter_upwards [ha] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (hp.potential_nonneg _),Real.inner_apply,hx,mul_comm]
  exact hp.potential_le _

theorem Reaction.potential_support (ha : Reaction P a F) (hb : Reaction P b G) (hp : Model P) :
    ⟪F,b-a⟫_ℝ ≤ (∫ x, potential P (b x) ∂dx g) - (∫ x, potential P (a x) ∂dx g) := by
  rw [L2.inner_def,← integral_sub (hb.potential_integrable hp) (ha.potential_integrable hp)]
  apply integral_mono_ae (L2.integrable_inner _ _)
    ((hb.potential_integrable hp).sub (ha.potential_integrable hp))
  filter_upwards [ha,Lp.coeFn_sub b a] with x hx hba
  rw [Real.inner_apply,hba,Pi.sub_apply,hx,mul_comm]
  exact hp.potential_support _ _

/-- The elliptic energy at a state and its distributional Laplacian. -/
def ellipticEnergy (P : Problem g) (a h : H g) : ℝ :=
  -⟪a,h⟫_ℝ / 2 + ∫ x, potential P (a x) ∂dx g

theorem elliptic_support (hp : Model P) (ha : Dirichlet a h) (hF : Reaction P a F)
    (hb : Dirichlet b k) (hG : Reaction P b G) :
    ellipticEnergy P a h + ⟪F-h,b-a⟫_ℝ ≤ ellipticEnergy P b k := by
  have he := (hb.sub ha).energy hp.geometry
  have hi := (mul_nonneg (gap_pos hp.geometry).le (sq_nonneg _)).trans he
  simp only [inner_sub_left,inner_sub_right] at hi
  unfold ellipticEnergy
  rw [inner_sub_left,inner_sub_right h]
  linarith only [hi,hF.potential_support hG hp,ha.symm_inner hb,
    real_inner_comm h b,real_inner_comm h a]

theorem elliptic_energy_le (hp : Model P) (ha : Dirichlet a h) (hF : Reaction P a F) :
    ellipticEnergy P a h ≤ ⟪a,F-h⟫_ℝ := by
  have h := elliptic_support hp ha hF (Dirichlet.zero g) (Reaction.zero hp)
  have hz : ellipticEnergy P 0 0 = 0 := by
    unfold ellipticEnergy
    have hi : (∫ x, potential P ((0:H g) x) ∂dx g) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with x hx
      rw [hx,Pi.zero_apply,potential,intervalIntegral.integral_same]
    rw [hi]; simp
  rwa [hz,zero_sub,inner_neg_right,← sub_eq_add_neg,sub_nonpos,real_inner_comm] at h

end HeatSelection
