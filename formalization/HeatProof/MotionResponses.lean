module

public import HeatProof.PhysicalMotion

/-!
Subinterval responses and exact agreement with the local equation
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


def drive (x : E g) := inside D.hg x.2 - p.ε • Shape x.1

theorem drive_cont : Continuous p.drive :=
  ((inside D.hg).continuous.comp continuous_snd).sub
    ((continuous_const (y := p.ε)).smul (shape_cont.comp continuous_fst))

namespace Motion
variable {p} (h : p.Motion S X)
include h

theorem arc : Arc 0 S X (p.rhs ∘ X) := h
theorem cont : ContinuousOn X S := h.arc.cont
theorem ref : Arc D.ref S X (p.force ∘ X) := p.motion_iff.mp h

theorem mono (hi : I ⊆ S) : p.Motion I X := h.arc.mono hi
theorem translate (t : ℝ) :
    p.Motion ((fun r => t+r) ⁻¹' S) (fun r => X (t+r)) := h.arc.shift t

theorem state (hs : Icc s t ⊆ S) (ht : s ≤ t) :
    Response (t-s) (X s).1 (offset s (p.drive ∘ X)) (offset s (firstPart X)) := by
  have he := h.arc.forward D.hg hs ht
  have hh : offset s (firstPart (total 0 X (p.rhs ∘ X))) =
      offset s (p.drive ∘ X) - offset s (firstPart X) := by
    funext r
    simp only [offset,firstPart,total,zero_apply,zero_add,Function.comp_apply,p.rhs_eq,Pi.sub_apply,
      drive]
    abel
  rwa [hh] at he

theorem adjoint (hs : Icc s t ⊆ S) (ht : s ≤ t) :
    Response (t-s) (X t).2 (backwards t (p.load ∘ X)) (backwards t (lastPart X)) := by
  have he := h.arc.backward D.hg hs ht
  have hh : -backwards t (lastPart (total 0 X (p.rhs ∘ X))) =
      backwards t (p.load ∘ X) - backwards t (lastPart X) := by
    funext r
    simp only [backwards,lastPart,total,zero_apply,zero_add,Function.comp_apply,p.rhs_eq,
      Pi.sub_apply,Pi.neg_apply,neg_sub]
  rwa [hh] at he

theorem localize {d : Decay D} {a δ : ℝ} (v : p.Valid d a δ) (hi : I ⊆ S)
    (hb : ∀ t ∈ I, PairBound (X t) a) : v.sheet.Orbit I X :=
  (h.ref.mono hi).congr (fun _ _ => rfl) (fun _ ht => v.agree (hb _ ht))

end Motion

end Datum.Params
end HeatSelection.Switch
