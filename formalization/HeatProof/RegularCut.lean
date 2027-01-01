module

public import HeatProof.TransportShift

/-!
# Uniform separation estimate at a cut with nonvanishing horizontal speed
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


structure RegularCut (u : Sample m d a δ τ θ) (c : ℝ) : Prop where
  flat : ∃ η, u.h.Flat η
  room : ‖u.x‖+innerSize b d δ a τ ≤ u.h.extent
  speed : 2*c ≤ |(u.h.dynamics u.x).1|

def travel (b : Bounds D) (d : Decay D) (δ a τ c : ℝ) :=
  min 1 (min (c/2) (innerSize b d δ a τ)/(growth d δ 1+1))

def stretch (b : Bounds D) (d : Decay D) (δ a τ c : ℝ) :=
  max (2*growth d δ 1/c) (1/(c*travel b d δ a τ c/4))

theorem travel_pos (b : Bounds D) (d : Decay D) (hδ : 0 < δ) (ha : 0 < a) (ht : 0 < τ)
    (hc : 0 < c) : 0 < travel b d δ a τ c := by
  have hh := gain d hδ 1
  exact lt_min one_pos (div_pos (lt_min (half_pos hc) (inner_pos _ _ _ ha ht)) (by positivity))

theorem stretch_pos (b : Bounds D) (d : Decay D) (hδ : 0 < δ) (ha : 0 < a) (ht : 0 < τ)
    (hc : 0 < c) : 0 < stretch b d δ a τ c := by
  have hh := travel_pos b d hδ ha ht hc
  exact lt_max_of_lt_right (by positivity)

namespace RegularCut
variable {u} (k : u.RegularCut c)
include k

theorem close (hc : 0 < c) (hx : ‖u.x-u.y‖ ≤ c*travel b d δ a τ c/4) :
    ∃ s, |s| ≤ 1 ∧ u.shifted c s := by
  let r := travel b d δ a τ c
  have hr : 0 < r := travel_pos _ _ u.h.planeLift.pos u.h.fit.positive u.pair.first.pos hc
  have he := gain d u.h.planeLift.pos 1
  have hi : (growth d δ 1+1)*r ≤ min (c/2) (innerSize b d δ a τ) :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  have hm : r ≤ 1 := min_le_left _ _
  obtain ⟨η,f⟩ := k.flat
  obtain ⟨s,hs,hv⟩ := u.aligned f hc hr hm (by linarith only [hr,(le_min_iff.mp hi).1])
    (by linarith only [k.room,hr,(le_min_iff.mp hi).2]) k.speed hx
  exact ⟨s,(abs_le.mpr hs).trans hm,hv⟩

theorem control (hc : 0 < c) (ht : |t| ≤ M) :
    ‖u.Z t‖ ≤ stretch b d δ a τ c*(‖u.h.flight u.x t‖+‖u.h.flight u.y t‖) +
      growth d δ M/(D.inertia/4*c)*u.mismatch := by
  have hp := u.h.planeLift.pos
  have hl := u.h.fit.positive
  have hj := u.pair.first.pos
  have hh := stretch_pos b d hp hl hj hc
  rcases le_total ‖u.x-u.y‖ (c*travel b d δ a τ c/4) with hx|hx
  · obtain ⟨s,hs,hv⟩ := k.close hc hx
    obtain ⟨η,f⟩ := k.flat
    exact (u.transport f hc hs hv ht).trans (add_le_add_left
      (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (norm_nonneg _))
        (norm_nonneg _) hh.le) _)
  have hr := travel_pos b d hp hl hj hc
  have hd : u.z ≤ 1/(c*travel b d δ a τ c/4) :=
    (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left hx u.pos.le).trans u.second)
  have hi := D.inertia_pos
  have hx' := gain d hp M
  have hm := u.mismatch_nn
  rw [Z_norm]
  exact (mul_le_mul (hd.trans (le_max_right _ _)) (norm_sub_le _ _) (norm_nonneg _) hh.le).trans
    (le_add_of_nonneg_right (by positivity))

end RegularCut

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
