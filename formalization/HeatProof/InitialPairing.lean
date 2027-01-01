module

public import HeatProof.InitialSmoothing

/-!
# The normalized symplectic defect of three shots with identical initial datum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum.Params
variable {D : Datum g} (p : Params D) {S I : Set ℝ} {X Z : ℝ → E g} {x y : E g} {s t T K : ℝ}

open Local
variable {A R M a b c r : ℝ} {z : E g} {Y : ℝ → E g}

namespace Tube
variable {p} (u : p.Tube A (t+1) X)
include u


theorem near (w : p.Tube A (t+1) Z) (ha : 1 ≤ A) (hm : 0 ≤ M) (hp : 0 < a)
    (he : (X 0).1 = (Z 0).1) (hi : ∀ r ∈ Icc 0 (t+1), ‖X r-Z r‖ ≤ M*a) :
    Near t (M*a) (smoothSize g M (p.lipRadius A*M)*a) X Z := by
  have hn := p.lipRadius_nn (zero_le_one.trans ha)
  refine ⟨fun r hr => hi _ (Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) hr),
    fun r hr => ?_⟩
  have hj := Arc.sub u.motion w.motion
  have hs := hj.initial_smoothing D.hg (show (X 0-Z 0).1 = 0 by rw [Prod.fst_sub,he,sub_self])
    (mul_nonneg hm hp.le) (mul_nonneg hn (mul_nonneg hm hp.le)) hi (fun s hs =>
      (p.rhs_lip ha (u.bounded _ hs) (w.bounded _ hs)).trans
        (mul_le_mul_of_nonneg_left (hi _ hs) hn)) hr
  apply hs.mono
  unfold smoothSize
  exact le_of_eq (by ring)

theorem from_start (v : p.Tube A (t+1) Y) (w : p.Tube A (t+1) Z) (ht : 0 ≤ t) (ha : 1 ≤ A)
    (hm : 0 ≤ M) (hp : 0 < a) (hq : 0 < b)
    (he : (X 0).1 = (Z 0).1) (hf : (Y 0).1 = (Z 0).1)
    (hi : ∀ r ∈ Icc 0 (t+1), ‖X r-Z r‖ ≤ M*a)
    (hj : ∀ r ∈ Icc 0 (t+1), ‖Y r-Z r‖ ≤ M*b) :
    |symp (increment X Z a t) (increment Y Z b t)| ≤
      p.drift A t M (smoothSize g M (p.lipRadius A*M))*(a+b) := by
  have hn := p.lipRadius_nn (zero_le_one.trans ha)
  have hl : t ≤ t+1 := le_add_of_nonneg_right zero_le_one
  have h := (u.mono hl).paired (v.mono hl) (w.mono hl) ht ha hm
    (show 0 ≤ smoothSize g M (p.lipRadius A*M) from by
      have := nashFactor_pos g
      unfold smoothSize
      positivity)
    hp hq (u.near w ha hm hp he hi) (v.near w ha hm hq hf hj)
  have hz : symp (increment X Z a 0) (increment Y Z b 0) = 0 := by
    simp [increment,symp,he,hf]
  rwa [hz,sub_zero] at h

end Tube

end Datum.Params
end HeatSelection.Switch
