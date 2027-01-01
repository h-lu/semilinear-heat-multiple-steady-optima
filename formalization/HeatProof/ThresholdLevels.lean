module

public import HeatProof.CenteredData

/-!
# Existence and uniqueness of each threshold on a line of centered data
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
open Prepared
namespace Oriented
variable {K₀ A B s t c r : ℝ} {u v : H g} {P : Settings D (enlarged K₀)}
    (o : P.Oriented A w)


def response (u : H g) (s : ℝ) := o.sigma (shiftBy u s)

theorem continuous (hu : u ∈ centered g K₀) : ContinuousOn (o.response u) (band K₀) :=
  o.sigma_cont.comp (show ContinuousOn (shiftBy u) (band K₀) by unfold shiftBy;fun_prop)
    (fun _ hs => shifted_bound hu hs)

theorem low_end (hu : u ∈ centered g K₀) (hk : 0 < K₀) :
    o.response u (-(width K₀)) < -w.d := by
  have hi := shifted_bound hu (left_mem_Icc.mpr (neg_le_self (width_pos hk).le) :
    -(width K₀) ∈ band K₀)
  apply o.lower_end hi
  filter_upwards [hu.2,shift_ae u (-(width K₀)),Lp.coeFn_zero ℝ 2 (dx g),hi]
    with ξ hh he hz ha
  rw [hz,Pi.zero_apply,mul_one]
  refine ⟨?_,?_⟩
  · rw [he]
    unfold width
    linarith only [(abs_le.mp hh).2]
  rw [zero_sub]
  exact (neg_le_abs _).trans (ha.trans P.cone_bound)

theorem high_end (hu : u ∈ centered g K₀) (hk : 0 < K₀) :
    0 < o.response u (width K₀) := by
  have hi := shifted_bound hu (right_mem_Icc.mpr (neg_le_self (width_pos hk).le) :
    width K₀ ∈ band K₀)
  apply o.upper_end hi
  filter_upwards [hu.2,shift_ae u (width K₀),Lp.coeFn_zero ℝ 2 (dx g),hi]
    with ξ hh he hz ha
  rw [hz,Pi.zero_apply,sub_zero,mul_one]
  refine ⟨?_,(le_abs_self _).trans (ha.trans P.cone_bound)⟩
  rw [he]
  unfold width
  linarith only [(abs_le.mp hh).1]

theorem reaches (hk : 0 < K₀) (hu : u ∈ centered g K₀) (hc : c ∈ Icc (-w.d) 0) :
    ∃ s ∈ band K₀, o.response u s = c :=
  intermediate_value_Icc (neg_le_self (width_pos hk).le) (o.continuous hu)
    ⟨(o.low_end hu hk).le.trans hc.1,hc.2.trans (o.high_end hu hk).le⟩

theorem once (hu : u ∈ centered g K₀) (hc : c ∈ Icc (-w.d) 0)
    (hs : s ∈ band K₀) (ht : t ∈ band K₀)
    (hx : o.response u s = c) (hy : o.response u t = c) : s = t := by
  have hh : |c| ≤ P.R/2 := by
    rw [abs_of_nonpos hc.2]
    linarith only [hc.1,o.inner,w.d_pos]
  rcases lt_trichotomy s t with h|h|h
  · exact (o.distinct (shifted_bound hu ht) (shifted_bound hu hs) (sub_pos.mpr h)
      (shift_gap u P.cone_large h) (by change |o.response u t| ≤ _;rwa [hy])
        (hy.trans hx.symm)).elim
  · exact h
  exact (o.distinct (shifted_bound hu hs) (shifted_bound hu ht) (sub_pos.mpr h)
    (shift_gap u P.cone_large h) (by change |o.response u s| ≤ _;rwa [hx])
      (hx.trans hy.symm)).elim

end Oriented

end Settings

end Datum
end HeatSelection.Switch
