module

public import HeatProof.MixedIncrements

/-!
# The Hilbert norm on the unrestricted side of a mixed increment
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

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}

namespace Sheet
variable {d : Decay D} {δ L : ℝ} (P : Sheet d δ L) {x y : Phase}

namespace Jet
variable {P} {A : ℝ} (j : Jet P A) {u v : Phase}


include j

theorem rectangle_all {a b : E g} (h : PairBound (a-b) R) (w : E g) :
    ‖P.field (a+w)-P.field (b+w)-(P.field a-P.field b)‖ ≤ A*R*‖w‖ := by
  induction w using ((poisson_dense D.hg).prodMap (poisson_dense D.hg)).induction_on with
  | hp =>
    have hc := P.cont
    exact isClosed_le (by fun_prop) (by fun_prop)
  | ih w =>
    have ha := (poisson_spec D.hg w.1).bounded D.hg
    have hb := (poisson_spec D.hg w.2).bounded D.hg
    apply j.rectangle h (M := max (smoothSize g ‖poisson D.hg w.1‖ ‖-w.1‖)
      (smoothSize g ‖poisson D.hg w.2‖ ‖-w.2‖))
    exact ⟨ha.mono (le_max_left _ _),hb.mono (le_max_right _ _)⟩

theorem increment {a x : E g} (h : PairBound (a-x) R) (b y : E g) :
    ‖P.field x-P.field y-(P.field a-P.field b)‖ ≤
      L*‖x-y-(a-b)‖+A*R*‖x-y‖ := by
  have he := j.rectangle_all h (y-x)
  rw [add_sub_cancel,norm_sub_rev y x] at he
  let r := a+(y-x)
  calc
    _ = ‖(P.field b-P.field r)+(P.field r-P.field y-(P.field a-P.field x))‖ := by
      congr 1
      abel
    _ ≤ _ := by
      apply (norm_add_le _ _).trans
      rw [show x-y-(a-b) = b-r by unfold r; abel]
      exact add_le_add (P.lip _ _) he

omit j in
theorem coarse_increment (x y a b : E g) :
    ‖P.field x-P.field y-(P.field a-P.field b)‖ ≤
      L*‖x-y-(a-b)‖+2*L*‖x-y‖ := by
  have hh := norm_le_norm_sub_add (a-b) (x-y)
  rw [norm_sub_rev (a-b) (x-y)] at hh
  apply (norm_sub_le _ _).trans
  linarith only [P.lip x y,P.lip a b,mul_le_mul_of_nonneg_left hh P.nonneg]

end Jet

end Sheet

end Spectral
end HeatSelection.Switch
