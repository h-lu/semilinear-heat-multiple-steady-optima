module

public import HeatProof.VariationStart

/-!
# Normalized differences solve the two heat equations with their full source differences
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
namespace Datum.Well
variable {D : Datum g} {w : D.Well} {K T z M C s t r k e a b c d : ℝ}
    {X Y : ℝ → E g} {S : Set ℝ} {p : Mode g}


def deltaPath (z : ℝ) (X Y : ℝ → E g) (t : ℝ) := z • (X t-Y t)

def driveDiff (w : D.Well) (z : ℝ) (X Y : ℝ → E g) (t : ℝ) :=
  z • (w.params.drive (X t)-w.params.drive (Y t))

def loadDiff (w : D.Well) (z : ℝ) (X Y : ℝ → E g) (t : ℝ) :=
  z • (w.params.load (X t)-w.params.load (Y t))

structure Increment (w : D.Well) (K T : ℝ) (X Y : ℝ → E g) : Prop where
  left : w.Shot K T X
  right : w.Shot K T Y
  slim : w.Slim

namespace Increment
variable (i : w.Increment K T X Y)
include i

theorem variation (z : ℝ) :
    D.Variation K w.ε (Icc 0 T) (deltaPath z X Y)
      (fun t => z • (w.params.force (X t)-w.params.force (Y t))) :=
  ⟨(i.left.motion.ref.sub i.right.motion.ref).smul z,
    fun _ ht => (i.right.sector i.slim ht _).scale z⟩

theorem forward (z : ℝ) (hi : S ⊆ Icc 0 T) :
    Forward S (firstPart (deltaPath z X Y)) (w.driveDiff z X Y) := by
  intro s t hs ht
  have hh := (((i.left.motion.arc.sub i.right.motion.arc).smul z).forward D.hg (hs.trans hi) ht)
  have he : offset s (firstPart (total 0 (z • (X-Y))
      (z • (w.params.rhs ∘ X-w.params.rhs ∘ Y)))) =
      offset s (w.driveDiff z X Y)-offset s (firstPart (deltaPath z X Y)) := by
    funext r
    simp only [offset,firstPart,total,zero_apply,zero_add,Function.comp_apply,
      Pi.smul_apply,Pi.sub_apply,Prod.smul_fst,Prod.fst_sub,w.params.rhs_eq,
      deltaPath,driveDiff,Params.drive,smul_sub]
    abel
  rw [he] at hh
  exact hh

theorem backward (z : ℝ) (hi : S ⊆ Icc 0 T) :
    Reverse S (lastPart (deltaPath z X Y)) (w.loadDiff z X Y) := by
  intro s t hs ht
  have hh := (((i.left.motion.arc.sub i.right.motion.arc).smul z).backward D.hg (hs.trans hi) ht)
  have he : -backwards t (lastPart (total 0 (z • (X-Y))
      (z • (w.params.rhs ∘ X-w.params.rhs ∘ Y)))) =
      backwards t (w.loadDiff z X Y)-backwards t (lastPart (deltaPath z X Y)) := by
    funext r
    simp only [backwards,lastPart,total,zero_apply,zero_add,Function.comp_apply,Pi.neg_apply,
      Pi.smul_apply,Pi.sub_apply,Prod.smul_snd,Prod.snd_sub,w.params.rhs_eq,
      deltaPath,loadDiff,smul_sub]
    abel
  rw [he] at hh
  exact hh

theorem load_cont (z : ℝ) : ContinuousOn (w.loadDiff z X Y) (Icc 0 T) :=
  (continuousOn_const (c := z)).smul ((w.params.load_cont.comp_continuousOn i.left.motion.cont).sub
    (w.params.load_cont.comp_continuousOn i.right.motion.cont))

end Increment

end Datum.Well
end HeatSelection.Switch
