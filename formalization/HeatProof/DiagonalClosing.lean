module

public import HeatProof.LinearClosing

/-!
# The compact periodic response problem for the diagonal operator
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


variable {R : ℝ}

def ClosedArc (V : Mat g) (t : ℝ) (X f : ℝ → E g) :=
  Arc V (Icc 0 t) X f ∧ X t = X 0

theorem diagonal_exists (hg : Allowed g) (ht : 0 < t) (hf : ContinuousOn f (Icc 0 t)) :
    ∃ X, ClosedArc 0 t X f := by
  obtain ⟨y,hy,he⟩ := linear_closure hg ht
    (dt_memLp (show ContinuousOn (firstPart f) (Icc 0 t) from hf.fst) 2)
  obtain ⟨p,hp,hh⟩ := linear_closure hg ht
    (dt_memLp (backwards_cont (show ContinuousOn (lastPart f) (Icc 0 t) from hf.snd)).neg 2)
  let X := fun r => (y r,backwards t p r)
  refine ⟨X,Arc.from_heat hg (hy.continuous.prodMk (backwards_cont hp.continuous)) hf hy ?_,?_⟩
  · change LinearHeat t (backwards t p t) _ (backwards t (backwards t p))
    rwa [backwards_invol,backwards_end]
  simp only [X,he,backwards_end,backwards_start,hh]

namespace ClosedArc

theorem components (h : ClosedArc 0 t X f) (hg : Allowed g) (ht : 0 < t) :
    LinearHeat t (firstPart X 0) (firstPart f) (firstPart X) ∧
    LinearHeat t (backwards t (lastPart X) 0) (-(backwards t (lastPart f)))
      (backwards t (lastPart X)) := by
  have h₁ := h.1.forward hg Subset.rfl ht.le
  have h₂ := h.1.backward hg Subset.rfl ht.le
  have he : total 0 X f = f := by funext r; simp [total]
  rw [he,zero_offset,zero_offset,sub_zero] at h₁
  rw [he,sub_zero] at h₂
  rw [backwards_start]
  exact ⟨h₁,h₂⟩

theorem diagonal_bound (h : ClosedArc 0 t X f) (hg : Allowed g) (ht : 0 < t) (hr : 0 ≤ R)
    (hf : ∀ r ∈ Icc 0 t, ‖f r‖ ≤ R) : ∀ r ∈ Icc 0 t, ‖X r‖ ≤ R/gap g := by
  obtain ⟨hy,hp⟩ := h.components hg ht
  have h₁ := linear_bound hg ht hy (by simp [firstPart,h.2]) hr (fun r h =>
    (norm_fst_le _).trans (hf r h))
  have h₂ := linear_bound hg ht hp (by simp [lastPart,h.2]) hr (by
    intro r hh
    rw [Pi.neg_apply,norm_neg]
    exact (norm_snd_le _).trans (hf (t-r) ⟨sub_nonneg.mpr hh.2,sub_le_self _ hh.1⟩))
  intro r hh
  rw [Prod.norm_def]
  refine max_le (h₁ r hh) ?_
  simpa only [backwards,lastPart,sub_sub_cancel] using
    h₂ (t-r) ⟨sub_nonneg.mpr hh.2,sub_le_self _ hh.1⟩

theorem sub (h : ClosedArc V t X f) (u : ClosedArc V t Y k) :
    ClosedArc V t (X-Y) (f-k) :=
  ⟨h.1.sub u.1,congrArg₂ (· - ·) h.2 u.2⟩

theorem add (h : ClosedArc V t X f) (u : ClosedArc V t Y k) :
    ClosedArc V t (X+Y) (f+k) :=
  ⟨h.1.add u.1,congrArg₂ (· + ·) h.2 u.2⟩

theorem smul (h : ClosedArc V t X f) (c : ℝ) : ClosedArc V t (c • X) (c • f) :=
  ⟨h.1.smul c,congrArg (c • ·) h.2⟩

theorem diagonal_unique (h : ClosedArc 0 t X f) (u : ClosedArc 0 t Y k) (hg : Allowed g)
    (ht : 0 < t) (he : EqOn f k (Icc 0 t)) : EqOn X Y (Icc 0 t) := by
  have hh := (h.sub u).diagonal_bound hg ht (le_refl 0)
    (by intro r hr; simp [he hr])
  intro r hr
  simpa [sub_eq_zero] using hh r hr

end ClosedArc

end Spectral
end HeatSelection.Switch
