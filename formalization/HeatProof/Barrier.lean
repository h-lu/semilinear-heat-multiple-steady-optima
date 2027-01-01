module

public import HeatProof.Nash

/-!
# A smooth one-sided test for the parabolic maximum principle

The test is zero below the level and strictly positive above it. Its
primitive detects the same level set and has a bounded subgradient.

-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


namespace Barrier

variable {k : ℝ}

def scalar (k : ℝ) (s : ℝ) := Real.smoothTransition (s-k)

theorem smooth (k : ℝ) : ContDiff ℝ ∞ (scalar k) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem mono (k : ℝ) : Monotone (scalar k) :=
  fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_right h k)

theorem zero (hk : 0 ≤ k) : scalar k 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hk)

theorem lip (k : ℝ) : ∃ K, LipschitzWith K (scalar k) := by
  obtain ⟨K,hK⟩ := Interpolation.globally_lipschitz id 0 one_pos 1
  have h : Interpolation.grid id 0 1 1 = Real.smoothTransition := by
    ext
    simp [Interpolation.grid]
  rw [h] at hK
  exact ⟨_,hK.comp (LipschitzWith.id.sub (LipschitzWith.const k))⟩

def problem (g : Geometry) (k : ℝ) : Problem g := ⟨1,scalar k,0⟩

theorem model (hg : Allowed g) (hk : 0 ≤ k) : Model (problem g k) :=
  ⟨hg,one_pos,(smooth k).of_le (by simp),mono k,zero hk,MemLp.zero⟩

def test (hk : 0 ≤ k) (x : H g) : H g := (lip k).choose_spec.compLp (zero hk) x

theorem test_ae (hk : 0 ≤ k) (x : H g) : Reaction (problem g k) x (test hk x) :=
  (lip k).choose_spec.coeFn_compLp (zero hk) x

theorem bound (hk : 0 ≤ k) (x : H g) : ‖test hk x‖ ≤ ‖ones g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [test_ae hk x,ones_ae (g := g)] with ξ ht ho
  rw [ht,ho,Real.norm_eq_abs,Real.norm_eq_abs,abs_one]
  exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).le.trans (Real.smoothTransition.le_one _)

def energy (k : ℝ) (x : H g) : ℝ := ∫ ξ, potential (problem g k) (x ξ) ∂dx g

theorem support (hg : Allowed g) (hk : 0 ≤ k) (x z : H g) :
    ⟪test hk x,z-x⟫_ℝ ≤ energy k z - energy k x :=
  (test_ae hk x).potential_support (test_ae hk z) (model hg hk)

theorem energy_lip (hg : Allowed g) (hk : 0 ≤ k) :
    LipschitzWith ⟨‖ones g‖,norm_nonneg _⟩ (energy (g := g) k) := by
  have h (x z : H g) : energy k x - energy k z ≤ ‖ones g‖ * dist x z := by
    have hi := support hg hk x z
    rw [← neg_sub x z,inner_neg_right] at hi
    rw [dist_eq_norm]
    exact (show energy k x - energy k z ≤ ⟪test hk x,x-z⟫_ℝ by linarith only [hi]).trans
      (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_right (bound hk _) (norm_nonneg _)))
  refine LipschitzWith.of_dist_le_mul fun x z => ?_
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨h x z,by rw [dist_comm];exact h z x⟩

theorem potential_zero (hg : Allowed g) (hk : 0 ≤ k) (s : ℝ) :
    potential (problem g k) s = 0 ↔ s ≤ k := by
  have hp := model hg hk
  constructor
  · intro he
    by_contra! h
    let v := (s+k)/2
    have h₁ : 0 < (problem g k).f v :=
      Real.smoothTransition.pos_of_pos (by unfold v; linarith)
    have h₂ := mul_pos (show 0 < s-v by unfold v;linarith) h₁
    linarith only [hp.potential_support v s,hp.potential_nonneg v,h₂,he]
  · intro hs
    have h := hp.potential_le s
    rw [show (problem g k).f s = 0 from
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs),mul_zero] at h
    exact h.antisymm (hp.potential_nonneg _)

theorem energy_nonneg (hg : Allowed g) (hk : 0 ≤ k) (x : H g) : 0 ≤ energy k x :=
  integral_nonneg fun _ => (model hg hk).potential_nonneg _

theorem energy_zero (hg : Allowed g) (hk : 0 ≤ k) (x : H g) :
    energy k x = 0 ↔ ∀ᵐ ξ ∂dx g, x ξ ≤ k := by
  unfold energy
  rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ =>
    (model hg hk).potential_nonneg _) ((test_ae hk x).potential_integrable (model hg hk))]
  exact eventually_congr (Eventually.of_forall fun ξ => potential_zero hg hk (x ξ))

end Barrier
end HeatSelection
