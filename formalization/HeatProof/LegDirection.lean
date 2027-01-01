module

public import HeatProof.Leg

/-!
A crossing of a well has strictly positive conserved energy
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

namespace Leg
variable {h} {S I : Set ℝ} {z y : ℝ → Spectral.Phase} (l : h.Leg S z)
include l


variable {η : ℝ} (u : h.Flat η)

theorem at_site (u : h.Flat η) (ht : t ∈ S) (i : Bool) (hx : (z t).1 = w.location i) :
    0 ≤ h.energy (z t) := by
  have he := (u.kinetic (l.pos_le ht) (l.vel_le ht)).1
  have hp : wellsProduct w (z t).1 = 0 := by
    cases i <;> simp [hx,Well.location,wellsProduct]
  rw [hp,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at he
  exact (mul_nonneg (div_nonneg D.inertia_pos.le (by norm_num)) (sq_nonneg _)).trans he

theorem crossing (u : h.Flat η) (hs : s ∈ S) (ht : t ∈ S) (i : Bool)
    (hl : (z s).1 ≤ w.location i) (hr : w.location i < (z t).1) :
    0 < h.energy (z s) := by
  obtain ⟨r,hx,hy⟩ := l.convex.isPreconnected.intermediate_value hs ht
    l.cont.fst.continuousOn (show w.location i ∈ Icc _ _ from ⟨hl,hr.le⟩)
  rw [l.conserve hs hx]
  refine (l.at_site u hx i hy).lt_of_ne ?_
  intro he
  have hv := u.below (l.pos_le hx) (l.vel_le hx) he.ge
  have hp : wellsProduct w (z r).1 = 0 := by
    cases i <;> simp [hy,Well.location,wellsProduct]
  rw [hp,abs_zero,mul_zero,abs_nonpos_iff] at hv
  have hh := l.fixed (i := i) (s := r) (Prod.ext hy hv) t
  rw [hh] at hr
  exact lt_irrefl _ hr

theorem vel_pos (u : h.Flat η) (hs : s ∈ S) (he : 0 < h.energy (z s))
    (hp : 0 < (z s).2) (ht : t ∈ S) : 0 < (z t).2 := by
  by_contra! hh
  obtain ⟨r,hx,hy⟩ := l.convex.isPreconnected.intermediate_value ht hs
    l.cont.snd.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hh,hp.le⟩)
  exact u.vertical_ne (l.pos_le hx) (l.vel_le hx) ((l.conserve hs hx) ▸ he) hy

theorem increasing (u : h.Flat η) (hs : s ∈ S) (he : 0 < h.energy (z s))
    (hp : 0 < (z s).2) : StrictMonoOn (fun t => (z t).1) S := by
  apply strictMonoOn_of_deriv_pos l.convex l.cont.fst.continuousOn
  intro t ht
  have hh := interior_subset ht
  rw [(l.qderiv t).deriv]
  exact (u.direction (l.pos_le hh) (l.vel_le hh) ((l.conserve hs hh) ▸ he.le)).1.mpr
    (l.vel_pos u hs he hp hh)


end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
