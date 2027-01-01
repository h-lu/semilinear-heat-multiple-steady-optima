module

public import HeatProof.LiftRay

/-!
# At most one normalized direction at the fast approach to zero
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

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i


theorem ray_extract (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u = 0) :
    ∃ x : Spectral.Phase, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => ray (h.left (F (σ n)) (Z (σ n)))) atTop (𝓝 x) := by
  have hi : ∀ᶠ n in atTop,
      ray (h.left (F n) (Z n)) ∈ Metric.closedBall 0 P.startFactor := by
    filter_upwards [i.launch (b := false) hu hs] with n hn
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hn.ray_size
  obtain ⟨x,_,σ,hσ,hx⟩ := (isCompact_closedBall _ _).tendsto_subseq' hi.frequently
  exact ⟨x,σ,hσ,hx⟩

theorem ray_snd (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u = 0)
    (hx : Tendsto (fun n => ray (h.left (F n) (Z n))) atTop (𝓝 x)) : x.2 = 1 := by
  apply tendsto_nhds_unique hx.snd_nhds
  apply tendsto_const_nhds.congr'
  filter_upwards [i.launch (b := false) hu hs] with n hn
  exact hn.ray_snd.symm

theorem ray_unique (j : h.Runs G W) (hu : ∀ n, (Z n 0).1 = u) (hv : ∀ n, (W n 0).1 = u)
    (hs : h.sigma u = 0)
    (hx : Tendsto (fun n => ray (h.left (F n) (Z n))) atTop (𝓝 x))
    (hy : Tendsto (fun n => ray (h.left (G n) (W n))) atTop (𝓝 y)) : x = y := by
  have ha := i.vanish hu hs
  have hb := j.vanish hv hs
  have he := symp_cont.continuousAt.tendsto.comp
    ((h.lift_ray_lim ha hx).prodMk_nhds (h.lift_ray_lim hb hy))
  have hh : |symp (h.entryMap x) (h.entryMap y)| ≤ 0 := by
    apply ge_of_tendsto P.pairing_lim
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    have hh := ((ha.snd_nhds.add hb.snd_nhds).const_mul
      (P.driftFull w r+P.driftLocal w r)).const_add (P.pairingError r)
    simp only [Prod.snd_zero,add_zero,mul_zero] at hh
    apply le_of_tendsto_of_tendsto he.abs hh
    filter_upwards [i.swift hu hs,j.swift hv hs,
      ((P.span_lim w).comp i.long).eventually (eventually_ge_atTop (r+1)),
      ((P.span_lim w).comp j.long).eventually (eventually_ge_atTop (r+1))] with n hi hj ht hw
    exact hi.pair hj (hu n) (hv n) hs hr ht hw
  have hu' := i.ray_snd hu hs hx
  have hv' := j.ray_snd hv hs hy
  rw [h.symp_entry,hu',hv',mul_one,one_mul,abs_nonpos_iff,mul_eq_zero] at hh
  exact Prod.ext (sub_eq_zero.mp (hh.resolve_left (h.h.density_pos 0).ne')) (hu'.trans hv'.symm)

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
