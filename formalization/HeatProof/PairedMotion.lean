module

public import HeatProof.FluxBall

/-!
# A normalized pairing estimate for three physical motions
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


structure Tube (p : Params D) (A t : ℝ) (X : ℝ → E g) : Prop where
  motion : p.Motion (Icc 0 t) X
  bounded : ∀ r ∈ Icc 0 t, PairBound (X r) A

def increment (X Z : ℝ → E g) (a t : ℝ) := a⁻¹ • (X t-Z t)

structure Near (t M R : ℝ) (X Z : ℝ → E g) : Prop where
  size : ∀ r ∈ Icc 0 t, ‖X r-Z r‖ ≤ M
  sup : ∀ r ∈ Icc 0 t, PairBound (X r-Z r) R

def drift (A t M R : ℝ) := 2*(p.stretch A).K A*R*M*M*t

namespace Tube
variable {p} (u : p.Tube A t X)
include u

theorem mono (hs : s ≤ t) : p.Tube A s X :=
  ⟨u.motion.mono (Icc_subset_Icc_right hs), fun r hr => u.bounded r (Icc_subset_Icc_right hs hr)⟩

theorem paired (v : p.Tube A t Y) (w : p.Tube A t Z) (ht : 0 ≤ t) (ha : 1 ≤ A)
    (hm : 0 ≤ M) (hr : 0 ≤ R) (hp : 0 < a) (hq : 0 < b)
    (hi : Near t (M*a) (R*a) X Z) (hj : Near t (M*b) (R*b) Y Z) :
    |symp (increment X Z a t) (increment Y Z b t)-
      symp (increment X Z a 0) (increment Y Z b 0)| ≤ p.drift A t M R*(a+b) := by
  have hk := (p.stretch A).K_nn (zero_le_one.trans ha)
  have e := Arc.sub u.motion w.motion
  have f := Arc.sub v.motion w.motion
  have h := e.symp_change f D.hg ht (C := 2*(p.stretch A).K A*(R*a+R*b)*(M*a)*(M*b))
    (fun r h => (p.bounded_flux ha (by positivity) (by positivity)
      (u.bounded r h) (v.bounded r h) (w.bounded r h) (hi.sup r h) (hj.sup r h)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hi.size r h) (by positivity)) (hj.size r h)
          (norm_nonneg _) (by positivity)))
  simp only [Pi.sub_apply] at h
  simp only [increment,smul_symp,symp_smul,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hp),
    abs_of_pos (inv_pos.mpr hq)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_pos.mpr hp).le)
    (inv_pos.mpr hq).le).trans_eq
  unfold drift
  field_simp

end Tube

end Datum.Params
end HeatSelection.Switch
