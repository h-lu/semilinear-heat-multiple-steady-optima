module

public import HeatProof.ZeroTraceStrong

/-!
# The state equation driven by the local adjoint
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Well
variable {D : Datum g} {w : D.Well} {A R S T K : ℝ} {x : H g} {u v : Input g}
    {y z p q : Path g} {W : H g → ℝ}


def reaction (w : D.Well) (x : H g) := x + w.ε • Shape x

theorem reaction_eq (w : D.Well) (x : H g) : Reaction w.task x (w.reaction x) := by
  filter_upwards [Shape_ae x,Lp.coeFn_add x (w.ε • Shape x),
    Lp.coeFn_smul w.ε (Shape x)] with ξ hs ha hm
  rw [reaction,ha,Pi.add_apply,hm,Pi.smul_apply,smul_eq_mul,hs]
  rfl

def law (w : D.Well) (y p : Path g) (r : ℝ) : H g :=
  -feedbackMap D.hg (p r)-w.reaction (y r)

theorem local_state (hy : Heat w.task T x u y) (h : LocalAdjoint w.task T y p)
    (hu : ∀ᵐ r ∂dt 0 T, u r = -cut (du_le_dx D.hg) (p r)) :
    LinearHeat T x (w.law y p) y := by
  have hc := hy.2.2.1
  have he : ContinuousOn (w.law y p) (Icc 0 T) :=
    ((feedbackMap D.hg).continuous.comp_continuousOn (h.continuous hy.1)).neg.sub
      (hc.add ((show ContinuousOn (fun _ => w.ε) (Icc 0 T) from continuousOn_const).smul (shape_cont.comp_continuousOn hc)))
  refine ⟨hy.1,dt_memLp he _,hc,hy.2.2.2.1,?_⟩
  intro s hs ht
  obtain ⟨v,l,F,hd,_,he⟩ := hy.balance D.hg hs ht le_rfl
  refine ⟨v,l,hd,?_⟩
  filter_upwards [he,ae_mono (dt_mono hs.le le_rfl) hu] with t hh hv
  have hF : F t = w.reaction (y t) :=
    Lp.ext (EventuallyEq.trans hh.1 (EventuallyEq.symm (w.reaction_eq (y t))))
  have hj := hh.2
  rw [hF,force,hv,map_neg] at hj
  rw [law,feedbackMap_apply,← hj]
  abel

end Datum.Well
end HeatSelection.Switch
