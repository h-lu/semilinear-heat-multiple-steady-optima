module

public import HeatProof.PairForces

/-!
# Propagating averaged bounds to a common time in opposite directions
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L : ℝ}
variable {r u d : ℝ}

theorem Derivatives.signed_change {E : ℝ → ℝ} (hg : Allowed g)
    (hx : Derivatives s T x v h) (ht : s ≤ T) (he : Integrable E (dt s T))
    (hb : ∀ᵐ t ∂dt s T, ‖x t‖^2 + ‖d • v t - h t‖^2 ≤ E t) :
    d * (‖x T‖^2 - ‖x s‖^2) ≤ ∫ r, E r ∂dt s T := by
  rw [hx.sq_change ht,← integral_const_mul]
  have hi := dt_inner_integrable (dt_memLp (hx.primitive.continuous ht) 2) hx.1
  refine integral_mono_ae ((hi.const_mul 2).const_mul d) he ?_
  filter_upwards [hx.2.2.2,hb] with t hd h'
  have hh := (heat_pairing (V := d • v t) hg hd).trans h'
  rw [real_inner_smul_right] at hh
  linarith only [hh]

theorem unit_average {E : ℝ → ℝ} (hE : Integrable E (dt s T)) (h : T - s = 1)
    (he : ∀ t ∈ Icc s T, M ≤ E t + K) :
    M ≤ (∫ r, E r ∂dt s T) + K := by
  have hi := integral_mono_ae (integrable_const M) (hE.add (integrable_const K))
    ((dt_ae_closed s T).mono fun t ht => he t ht)
  have ht : s ≤ T := by linarith
  simpa only [Pi.add_apply,integral_add hE (integrable_const K),integral_const,dt_univ ht,
    h,one_smul] using hi

theorem PairForces.point (hf : PairForces s T x p v q h l L) (hg : Allowed g)
    (hx : Derivatives s T x v h) (hp : Derivatives s T p q l) (hL : 0 ≤ L)
    (hs : s ≤ t-1) (ht : t+1 ≤ T) :
    pairSq (x t) (p t) ≤ (4+2*L) * ∫ r, pairSq (x r) (p r) ∂dt (t-1) (t+1) := by
  have hst : s ≤ T := by linarith
  let E (r : ℝ) := pairSq (x r) (p r)
  have hi : Integrable E (dt s T) := pair_integrable (dt_memLp (hx.primitive.continuous hst) 2)
    (dt_memLp (hp.primitive.continuous hst) 2)
  let I := ∫ r, E r ∂dt (t-1) (t+1)
  have hi' := hi.mono_measure (dt_mono hs ht)
  have hb {r u : ℝ} (hr : t-1 ≤ r) (hu : u ≤ t+1) : (∫ a, E a ∂dt r u) ≤ I :=
    integral_mono_measure (dt_mono hr hu) (Eventually.of_forall fun _ => pairSq_nonneg _ _) hi'
  have hc {r u : ℝ} (hr : t-1 ≤ r) (hu : u ≤ t+1) :
      (∫ a, (1+L)*E a ∂dt r u) ≤ (1+L)*I := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb hr hu) (by positivity)
  have h₁ : ‖x t‖^2 ≤ I + (1+L)*I := by
    refine le_trans ?_ (add_le_add_left (hb le_rfl (by linarith : t ≤ t+1)) _)
    refine unit_average (hi'.mono_measure (dt_mono le_rfl (by linarith))) (by ring) ?_
    intro r hr
    have h₀ : t ≤ t+1 := by linarith
    have hd := dt_mono (hs.trans hr.1) (h₀.trans ht)
    have hh := (hx.restrict (hs.trans hr.1) (h₀.trans ht)).signed_change (d := 1)
      hg hr.2 ((hi.mono_measure hd).const_mul (1+L)) (by
        filter_upwards [ae_mono hd hf] with a ha
        simp only [one_smul,E,pairSq] at *
        linarith only [ha,sq_nonneg ‖p a‖,sq_nonneg ‖-q a-l a‖])
    have hw := hh.trans (hc hr.1 h₀)
    unfold E pairSq
    linarith only [hw,sq_nonneg ‖p r‖]
  have h₂ : ‖p t‖^2 ≤ I + (1+L)*I := by
    refine le_trans ?_ (add_le_add_left (hb (by linarith : t-1 ≤ t) le_rfl) _)
    refine unit_average (hi'.mono_measure (dt_mono (by linarith) le_rfl)) (by ring) ?_
    intro r hr
    have h₀ : t-1 ≤ t := by linarith
    have hd := dt_mono (hs.trans h₀) (hr.2.trans ht)
    have hh := (hp.restrict (hs.trans h₀) (hr.2.trans ht)).signed_change (d := -1)
      hg hr.1 ((hi.mono_measure hd).const_mul (1+L)) (by
        filter_upwards [ae_mono hd hf] with a ha
        simp only [neg_one_smul,E,pairSq] at *
        linarith only [ha,sq_nonneg ‖x a‖,sq_nonneg ‖v a-h a‖])
    have hw := hh.trans (hc h₀ hr.2)
    unfold E pairSq
    linarith only [hw,sq_nonneg ‖x r‖]
  change ‖x t‖^2 + ‖p t‖^2 ≤ (4+2*L)*I
  linarith only [h₁,h₂]

end HeatSelection
