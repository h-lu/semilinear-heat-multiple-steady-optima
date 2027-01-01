module

public import HeatProof.DifferentiableSheet

/-!
# Recovery of the operator graph at differentiability points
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

variable {δ M K : ℝ} {u v p q : ℝ → ℝ}


theorem Arc.integrated (h : Arc V univ X f) (a t : ℝ) :
    Graph V (∫ r in a..t, X r) (X t-X a-∫ r in a..t, f r) := by
  rcases le_total a t with ht|ht
  · exact h.eq (subset_univ _) ht
  have he := (h.eq (subset_univ _) ht).smul (-1)
  rw [intervalIntegral.integral_symm (f := X),intervalIntegral.integral_symm (f := f)]
  simp only [neg_one_smul] at he
  convert he using 1
  abel

theorem primitive_point {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {x : ℝ → W} (hc : Continuous x) (s t : ℝ) :
    HasDerivAt (fun b => ∫ r in s..b, x r) (x t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem Arc.point {x : E g} (h : Arc V univ X f) (hg : Allowed g)
    (hd : HasDerivAt X x t) : Graph V (X t) (x-f t) := by
  have hx := primitive_point (continuousOn_univ.mp h.cont) t t
  have hf := primitive_point (continuousOn_univ.mp h.force) t t
  have hh := ((hd.sub_const (X t)).sub hf).sub (V.hasFDerivAt.comp_hasDerivAt t hx)
  have he := (G hg).hasFDerivAt.comp_hasDerivAt t hh
  exact (graph_iff hg).mpr (hx.unique (he.congr_of_eventuallyEq (Eventually.of_forall
    (fun r => (graph_iff hg).mp (h.integrated t r)))))

def nilpotent : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Phase →L[ℝ] ℝ)

theorem Arc.vel_deriv (h : Arc D.ref univ X f) (t : ℝ) :
    HasDerivAt (fun r => D.velCoord (X r)) (D.velCoord (f t)) t := by
  rw [h.center_form.1]
  exact (primitive_point (D.velCoord.continuous.comp (continuousOn_univ.mp h.force))
    (0:ℝ) t).const_add _

theorem Arc.pos_deriv (h : Arc D.ref univ X f) (t : ℝ) :
    HasDerivAt (fun r => D.posCoord (X r)) (D.velCoord (X t)+D.posCoord (f t)) t := by
  rw [h.center_form.2]
  exact (primitive_point (x := fun r => D.velCoord (X r)+D.posCoord (f r))
    ((D.velCoord.continuous.comp (continuousOn_univ.mp h.cont)).add
      (D.posCoord.continuous.comp (continuousOn_univ.mp h.force))) (0:ℝ) t).const_add _

theorem Arc.phase_deriv (h : Arc D.ref univ X f) (t : ℝ) :
    HasDerivAt (fun r => coords D (X r)) (nilpotent (coords D (X t))+coords D (f t)) t := by
  change HasDerivAt _ (D.velCoord (X t)+D.posCoord (f t),0+D.velCoord (f t)) _
  rw [zero_add]
  exact (h.pos_deriv t).prodMk (h.vel_deriv t)

end Spectral
end HeatSelection.Switch
