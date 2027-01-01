module

public import HeatProof.PassBounds

/-!
# Flight time error on a crossing portion separated from the other stationary position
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


def passConstant (i : Bool) (c : ℝ) :=
  h.passError i * (distanceFactor m c)^2 * h.passFactor i

theorem Flat.pass_nonneg {h : Patch m w d a δ} {η : ℝ} (u : h.Flat η) (i : Bool) (c : ℝ) :
    0 ≤ h.passConstant i c :=
  mul_nonneg (mul_nonneg (u.pass_nn i) (sq_nonneg _)) (u.pass_factor_pos _).le

namespace Leg
variable {h} {S I : Set ℝ} {z y : ℝ → Spectral.Phase} (l : h.Leg S z)
include l

variable {η c V : ℝ} (u : h.Flat η)
include u

theorem pass_clock (i : Bool) (hc : 0 < c) (he : 0 < V) (hs : s ≤ t)
    (hi : Icc s t ⊆ S)
    (hv : ∀ r ∈ Icc s t, h.energy (z r) = V ∧ 0 < (z r).2 ∧
      c ≤ |(z r).1-w.location (!i)|) :
    ClockBound s t (w.rate i) (h.passConstant i c) (h.passWeight i*V)
      ((z s).1-w.location i) ((z t).1-w.location i) := by
  apply read_interval hs (mul_pos (u.pass_pos i) he) (fun r => (l.qderiv r).sub_const _)
  intro r hr
  obtain ⟨hj,hk,hn⟩ := hv _ hr
  rw [← hj]
  have hd := hi hr
  have hx := l.inside r hd
  have hp : 0 < h.energy (z r) := hj.symm ▸ he
  have hy : 0 < (h.dynamics (z r)).1 := u.up hx hp.le hk
  apply ratio_error (u.pass_nn i) (norm_nonneg (z r-saddle w i))
    (clockRadius_pos (mul_pos (u.pass_pos i) hp) _) (h.roots i).1.pos hy
    (u.by_speed i hx hp hk hc hn) (u.by_position i hx hp)
  rw [clockRadius_sq (mul_pos (u.pass_pos i) hp).le]
  exact u.pass_residual i hx

end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
