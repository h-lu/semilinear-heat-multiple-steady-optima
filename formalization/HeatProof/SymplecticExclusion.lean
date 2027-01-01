module

public import HeatProof.RealPolePair

/-!
# Orthogonality to the slow subspace off the two roots
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {X Y Z F : E g} {hg : Allowed g} {r t : ℝ}


def Clear (V : Mat g) (F : E g) (σ : ℝ) : Prop :=
  ∀ ⦃ν X Y⦄, EigenPair V σ ν X Y → symp F X = 0 → symp F Y = 0 → X = 0 ∧ Y = 0

theorem EigenPair.orthogonal {s : ℂ} (he : EigenPair V s.re s.im X Y)
    (hv : Symplectic V) (hf : Graph V Z (r • Z)) (hn : s ≠ -(r:ℂ)) :
    symp Z X = 0 ∧ symp Z Y = 0 := by
  have ha := hv hf he.1
  have hb := hv hf he.2
  rw [symp_sub,symp_smul,symp_smul,symp_smul,symp_skew X] at ha
  rw [symp_add,symp_smul,symp_smul,symp_smul,symp_skew Y] at hb
  have hc : 0 < (s.re+r)^2+s.im^2 := by
    by_contra! h
    have hr := sq_eq_zero_iff.mp (((le_add_of_nonneg_right (sq_nonneg _)).trans h).antisymm
      (sq_nonneg _))
    have hi := sq_eq_zero_iff.mp (((le_add_of_nonneg_left (sq_nonneg _)).trans h).antisymm
      (sq_nonneg _))
    exact hn (Complex.ext (by simp [eq_neg_of_add_eq_zero_left hr]) (by simp [hi]))
  constructor
  · apply (mul_eq_zero.mp (show ((s.re+r)^2+s.im^2)*symp Z X = 0 from ?_)).resolve_left hc.ne'
    linarith only [congrArg ((s.re+r)*·) ha,congrArg (s.im*·) hb]
  apply (mul_eq_zero.mp (show ((s.re+r)^2+s.im^2)*symp Z Y = 0 from ?_)).resolve_left hc.ne'
  linarith only [congrArg ((s.re+r)*·) hb,congrArg (s.im*·) ha]

end Spectral
open Spectral
namespace Datum.Root
variable {D : Datum g} {V : Mat g} {r : ℝ} {s : ℂ} {X Y : E g}

theorem away (h : D.Root V r) (hc : Clear V (D.slopeVector V (-r) r) s.re)
    (h₁ : s ≠ (r:ℂ)) (h₂ : s ≠ -(r:ℂ)) (he : EigenPair V s.re s.im X Y) :
    X = 0 ∧ Y = 0 := by
  have hp := he.orthogonal h.sym h.eigen_pos h₂
  have hm := he.orthogonal h.sym h.eigen_neg (by rwa [Complex.ofReal_neg,neg_neg])
  have aux (Z : E g) (ha : symp (D.branch V r) Z = 0)
      (hb : symp (D.branch V (-r)) Z = 0) : symp (D.slopeVector V (-r) r) Z = 0 := by
    have hi := congrArg (fun W => symp W Z) (h.minus.divide h.plus)
    simp only [sub_symp,ha,hb,sub_zero,sub_neg_eq_add,smul_symp] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (add_pos h.pos h.pos).ne'
  exact hc he (aux _ hp.1 hm.1) (aux _ hp.2 hm.2)

end Datum.Root
end HeatSelection.Switch
