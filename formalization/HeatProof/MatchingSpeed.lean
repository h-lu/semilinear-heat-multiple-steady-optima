module

public import HeatProof.MatchingRoom

/-!
# A uniform inverse estimate after translating one of the two central trajectories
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
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {d : Decay D}
    {a δ τ θ K L M s t r q v R : ℝ} {p : Mode g}

namespace Sample
variable (u : Sample m d a δ τ θ)

variable {U : ℕ → Sample m d a δ τ θ} {σ : ℕ → ℕ}

variable {η c : ℝ}


theorem short_move (f : u.h.Flat η) (ht : |t| ≤ 1) :
    ‖u.h.flight u.x t-u.x‖ ≤ growth d δ 1*|t| := by
  have hx := u.pair.first.central.inside 0 left_mem_uIcc
  rw [flight_zero] at hx
  have hp := gain d u.h.planeLift.pos 1
  have hi (r) (hr : r ∈ uIcc 0 t) :
      ‖u.h.dynamics (u.h.flight u.x r)‖ ≤ growth d δ 1 := by
    have he := u.flow_size u.x (abs_between (by norm_num) ht hr)
    linarith only [f.dynamics_le (u.h.flight u.x r),he,
      mul_le_mul_of_nonneg_left (hx.trans u.h.extent_lt.le) hp,hp]
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (u.h.flight_deriv u.x r).hasDerivWithinAt)
    hi (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  rwa [flight_zero,sub_zero,Real.norm_eq_abs] at he

def shifted (c : ℝ) (t : ℝ) :=
  c*|t| ≤ ‖u.x-u.y‖ ∧
    D.inertia/4*c*‖u.h.flight u.x t-u.y‖ ≤ |u.h.energy u.x-u.h.energy u.y|

theorem aligned (f : u.h.Flat η) (hc : 0 < c)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hv : growth d δ 1*r ≤ c/2)
    (hx : ‖u.x‖+growth d δ 1*r ≤ u.h.extent)
    (hs : 2*c ≤ |(u.h.dynamics u.x).1|) (hy : ‖u.x-u.y‖ ≤ c*r/4) :
    ∃ t ∈ Icc (-r) r, u.shifted c t := by
  have hy' := u.pair.second.central.inside 0 left_mem_uIcc
  rw [flight_zero] at hy'
  have hm (t) (ht : t ∈ Icc (-r) r) : ‖u.h.flight u.x t-u.x‖ ≤ growth d δ 1*r :=
    (u.short_move f ((abs_le.mpr ht).trans hr')).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (gain d u.h.planeLift.pos 1))
  have hl := u.h.leg (x := u.x) (convex_Icc (-r) r) (fun t ht => by
    linarith only [norm_le_norm_sub_add (u.h.flight u.x t) u.x,hm t ht,hx])
  have h₀ : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
  have hn : |(u.h.flight u.x 0).1-u.y.1| ≤ ‖u.x-u.y‖ := by
    rw [flight_zero];exact norm_fst_le (u.x-u.y)
  obtain ⟨t,ht,he,hc'⟩ := match_time hr hc (fun t _ => hl.qderiv t)
    (fun t ht => f.speed_lower hs ((hm t ht).trans hv)) (hn.trans hy)
  refine ⟨t,ht,hc'.trans hn,?_⟩
  have hv' : ‖u.y-u.x‖ ≤ c/2 := by
    rw [norm_sub_rev]
    linarith only [hy,mul_le_mul_of_nonneg_left hr' hc.le,hc]
  have hr'' : (u.y.1,(u.h.flight u.x t).2) = u.h.flight u.x t := by rw [← he]
  have ht' : ‖(u.y.1,(u.h.flight u.x t).2)-u.x‖ ≤ c/2 := by
    rw [hr'']
    exact (hm t ht).trans hv
  have h₁ := f.energy_match (s := u.y.2) hs hc ht' hv' ((norm_fst_le u.y).trans hy')
    (hl.vel_le ht) ((norm_snd_le u.y).trans hy')
  rw [hr'',hl.conserve ht h₀,flight_zero] at h₁
  exact h₁

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
