module

public import HeatProof.Minty

/-!
# Strong measurability of the reaction along an admissible trajectory

Clipping the state gives continuous maps between spatial L² spaces.
At a graph point the true reaction dominates the clipping error.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {a F : H g}

def clip (n : ℕ) (x : ℝ) : ℝ := min (max x (-(n:ℝ))) (n:ℝ)

theorem clip_mem (n : ℕ) (x : ℝ) : clip n x ∈ Icc (-(n:ℝ)) (n:ℝ) :=
  ⟨le_min (le_max_right _ _) (neg_le_self (Nat.cast_nonneg n)),min_le_right _ _⟩

theorem clip_zero (n : ℕ) : clip n 0 = 0 := by
  rw [clip,max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg n)),min_eq_left (Nat.cast_nonneg n)]

theorem clip_lipschitz (n : ℕ) : LipschitzWith 1 (clip n) :=
  (LipschitzWith.id.max_const _).min_const _

theorem clip_eventually (x : ℝ) : ∀ᶠ n : ℕ in atTop, clip n x = x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
  obtain ⟨h1,h2⟩ := abs_le.mp hn
  rw [clip,max_eq_left h1,min_eq_left h2]

theorem clip_error (hp : Model P) (n : ℕ) (x : ℝ) :
    ‖P.f (clip n x) - P.f x‖ ≤ ‖P.f x‖ := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total 0 x with hx|hx
  · have h : clip n x ∈ Icc 0 x := ⟨le_min (hx.trans (le_max_left _ _)) hn,
      (min_le_left _ _).trans (max_le le_rfl ((neg_nonpos.mpr hn).trans hx))⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (hp.mono h.2))]
    linarith only [hp.mono h.1,hp.f_zero,le_abs_self (P.f x)]
  · have h : clip n x ∈ Icc x 0 := ⟨le_min (le_max_left _ _) (hx.trans hn),
      (min_le_left _ _).trans (max_le hx (neg_nonpos.mpr hn))⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (hp.mono h.1))]
    linarith only [hp.mono h.2,hp.f_zero,neg_le_abs (P.f x)]

theorem Model.clipped_lip (hp : Model P) (n : ℕ) :
    ∃ K, LipschitzWith K (P.f ∘ clip n) := by
  obtain ⟨K,hK⟩ := hp.smooth.contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-(n:ℝ)) n) isCompact_Icc
  refine ⟨K,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h := (clip_lipschitz n).dist_le_mul x y
  rw [NNReal.coe_one,one_mul] at h
  exact (hK.dist_le_mul _ (clip_mem n x) _ (clip_mem n y)).trans
    (mul_le_mul_of_nonneg_left h K.coe_nonneg)

def clippedReaction (hp : Model P) (n : ℕ) : H g → H g :=
  (hp.clipped_lip n).choose_spec.compLp (by rw [Function.comp_apply,clip_zero,hp.f_zero])

theorem clipped_continuous (hp : Model P) (n : ℕ) : Continuous (clippedReaction hp n) :=
  (hp.clipped_lip n).choose_spec.continuous_compLp _

theorem clipped_ae (hp : Model P) (n : ℕ) (a : H g) :
    ∀ᵐ x ∂dx g, clippedReaction hp n a x = P.f (clip n (a x)) :=
  (hp.clipped_lip n).choose_spec.coeFn_compLp (by rw [Function.comp_apply,clip_zero,hp.f_zero]) a

theorem Reaction.clipped_limit (hf : Reaction P a F) (hp : Model P) :
    Tendsto (fun n => clippedReaction hp n a) atTop (𝓝 F) := by
  let b n := clippedReaction hp n a - F
  have hb (n) : ∀ᵐ x ∂dx g, b n x = P.f (clip n (a x)) - P.f (a x) := by
    filter_upwards [Lp.coeFn_sub (clippedReaction hp n a) F,clipped_ae hp n a,hf]
      with x h1 h2 h3
    rw [show b n x = _ from h1,Pi.sub_apply,h2,h3]
  have hl : Tendsto (fun n => ∫ x, ‖b n x‖^2 ∂dx g) atTop (𝓝 0) := by
    rw [← integral_zero (μ := dx g) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖ ^ 2)
      (fun n => (norm_sq_integrable (Lp.memLp (b n))).aestronglyMeasurable)
      (norm_sq_integrable (Lp.memLp F)) (fun n => ?_) ?_
    · filter_upwards [hb n,hf] with x h1 h2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),h1,h2]
      exact pow_le_pow_left₀ (norm_nonneg _) (clip_error hp _ _) _
    · filter_upwards [ae_all_iff.mpr hb] with x h
      apply tendsto_const_nhds.congr'
      filter_upwards [clip_eventually (a x)] with n hn
      simp [h n,hn]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [← norm_sq_L2,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hl.sqrt

end HeatSelection
