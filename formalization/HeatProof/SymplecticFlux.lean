module

public import HeatProof.InitialSwitch

/-!
# Change of the symplectic pairing along two heat arcs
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


def paired (X Y f k : ℝ → E g) (t : ℝ) :=
  ⟪(f t).1,(Y t).2⟫_ℝ + ⟪(X t).1,(k t).2⟫_ℝ

namespace Arc
variable (h : Arc 0 (Icc 0 t) X f) (j : Arc 0 (Icc 0 t) Y k)
include h j

theorem flux (hg : Allowed g) (ht : 0 ≤ t) :
    ⟪(X t).1,(Y t).2⟫_ℝ-⟪(X 0).1,(Y 0).2⟫_ℝ =
      ∫ r, paired X Y f k r ∂dt 0 t := by
  have hh := (h.forward hg Subset.rfl ht).pairing (j.backward hg Subset.rfl ht)
  simpa only [sub_zero,offset,zero_add,firstPart,lastPart,total,zero_apply,sub_self,
    backwards,Pi.neg_apply,sub_sub_cancel,inner_neg_right,sub_neg_eq_add,paired] using hh

theorem paired_int : Integrable (paired X Y f k) (dt 0 t) :=
  dt_cont_int ((h.force.fst.inner (𝕜 := ℝ) j.1.snd).add (h.1.fst.inner (𝕜 := ℝ) j.force.snd))

theorem symp_integral (hg : Allowed g) (ht : 0 ≤ t) :
    symp (X t) (Y t)-symp (X 0) (Y 0) =
      ∫ r, symp (f r) (Y r)+symp (X r) (k r) ∂dt 0 t := by
  have he : (fun r => symp (f r) (Y r)+symp (X r) (k r)) =
      fun r => paired X Y f k r-paired Y X k f r := by
    funext r
    rw [symp,symp,paired,paired,real_inner_comm (f r).2,real_inner_comm (X r).2]
    ring
  rw [he,integral_sub (h.paired_int j) (j.paired_int h),← h.flux j hg ht,
    ← j.flux h hg ht,symp,symp,real_inner_comm (X t).2,real_inner_comm (X 0).2]
  ring

theorem symp_change (hg : Allowed g) (ht : 0 ≤ t) {C : ℝ}
    (hc : ∀ r ∈ Icc 0 t, |symp (f r) (Y r)+symp (X r) (k r)| ≤ C) :
    |symp (X t) (Y t)-symp (X 0) (Y 0)| ≤ C*t := by
  rw [h.symp_integral j hg ht,← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le_const (μ := dt 0 t)
    (f := fun r => symp (f r) (Y r)+symp (X r) (k r)) (C := C)
    ((dt_ae_closed 0 t).mono fun r hr => hc r hr)
  rwa [dt_univ ht,sub_zero] at hh

end Arc
end Spectral
end HeatSelection.Switch
