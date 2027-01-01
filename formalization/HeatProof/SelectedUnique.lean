module

public import HeatProof.SamePrice

/-!
# Eventual uniqueness of the actual minimizing input and state at a fixed datum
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
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}

namespace Prepared
variable {P} (h : P.Prepared w)


theorem unique (hu : BoundedBy u K) (ha : h.h.Shear P.tolerance) :
    EventuallyUnique w.task u := by
  obtain ⟨T₀,hT⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (h.same_price u ha))
  refine ⟨T₀,(hT _ le_rfl).1,?_⟩
  intro T ht
  obtain ⟨ht',hj⟩ := hT T ht
  obtain ⟨f,y,hy,_⟩ := w.model.optimal_exists ht'.le u
  obtain ⟨R,hr,hh⟩ := w.model.optimal_system P.nn
  obtain ⟨p,hp⟩ := hh hu hy
  have hi {v : Input g} {z q : Path g} (hz : Optimal w.task T u v z)
      (hq : System w.model T u v z q R) : w.Best K T (w.optPath z q) := by
    refine ⟨Well.shot_of_system hq hr P.nn hu,v,?_,hq.input.mono fun _ h' => w.input_eq h'⟩
    change Optimal w.task T (z 0) v z
    rwa [hz.1.2.2.2.1]
  refine ⟨f,y,hy,?_⟩
  intro v z hz
  obtain ⟨q,hq⟩ := hh hu hz
  have he := hj _ _ (hi hz hq) (hi hy hp) hz.1.2.2.2.1 hy.1.2.2.2.1
  have h₀ : q 0 = p 0 := by
    have hh : w.terminal-q 0 = w.terminal-p 0 := congrArg Prod.snd he
    simpa only [sub_sub_cancel] using congrArg (fun z => w.terminal-z) hh
  have hm := Well.local_unique (w := w) hz.1 hy.1 hq.adj.2.2 hp.adj.2.2 hq.input hp.input
    hq.stateBound hp.stateBound hp.adjBound ht' h₀
  refine ⟨?_,fun t ht => (hm t ht).1⟩
  filter_upwards [hq.input,hp.input,dt_ae_closed 0 T] with t hx hy ht
  rw [hx,hy,(hm _ ht).2]

end Prepared

end Settings

end Datum
end HeatSelection.Switch
