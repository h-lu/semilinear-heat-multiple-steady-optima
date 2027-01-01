module

public import HeatProof.TrackingWindow

/-!
# Mixed increments obtained by differentiating in a spatially bounded direction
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


theorem scale_bounded {x : H g} (h : BoundedBy x R) (c : ℝ) :
    BoundedBy (c • x) (‖c‖*R) := by
  filter_upwards [h,Lp.coeFn_smul c x] with ξ hi he
  rw [he,Pi.smul_apply,smul_eq_mul,abs_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

theorem PairBound.smul {x : E g} (h : PairBound x R) (c : ℝ) :
    PairBound (c • x) (‖c‖*R) := ⟨scale_bounded h.1 _,scale_bounded h.2 _⟩

namespace Sheet.Jet
variable {d : Decay D} {δ L A M : ℝ} {P : Sheet d δ L} (j : Jet P A)
    {x y z w u : E g}

theorem line (hu : PairBound u M) (x : E g) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P.field (x+s • u)) (j.J (x+t • u) u) t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun r => A*M*‖u‖*‖r-t‖) (𝓝 t) (𝓝 0) := by
    simpa only [id_eq,sub_self,norm_zero,mul_zero] using
      ((tendsto_id.sub (tendsto_const_nhds (x := t))).norm.const_mul (A*M*‖u‖) :
        Tendsto _ (𝓝 t) _)
  filter_upwards [ht.eventually_lt_const hc] with s hs
  have he : x+s • u-(x+t • u) = (s-t) • u := by rw [add_sub_add_left_eq_sub,sub_smul]
  have hh := j.remain (z := x+s • u) (w := x+t • u) (he.symm ▸ hu.smul (s-t))
  rw [he,map_smul,norm_smul] at hh
  apply hh.trans
  exact (le_of_eq (by ring : A*(‖s-t‖*M)*(‖s-t‖*‖u‖) =
    A*M*‖u‖*‖s-t‖*‖s-t‖)).trans (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))

include j

theorem rectangle (h : PairBound (x-y) R) (hu : PairBound u M) :
    ‖P.field (x+u)-P.field (y+u)-(P.field x-P.field y)‖ ≤ A*R*‖u‖ := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => ((j.line hu x s).sub (j.line hu y s)).hasDerivWithinAt)
    (C := A*R*‖u‖) (by
      intro s _
      have he := j.change (z := x+s • u) (w := y+s • u) (R := R) (by
        rw [add_sub_add_right_eq_sub];exact h)
      exact ((j.J (x+s • u)-j.J (y+s • u)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
  simpa only [Pi.sub_apply,one_smul,zero_smul,add_zero] using hh

end Sheet.Jet

end Spectral
end HeatSelection.Switch
