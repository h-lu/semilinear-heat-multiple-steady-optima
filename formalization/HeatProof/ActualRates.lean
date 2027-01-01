module

public import HeatProof.HamiltonianLimit

/-!
# The two chosen simple rates are genuine nearest spectral points
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable {D : Datum g} {w : ℕ → D.Well} {σ : ℕ → ℕ} {d : ℝ} {u : U g}


open Spectral

def Well.rate (w : D.Well) (i : Bool) : ℝ := by
  classical
  exact if h : ∃ s, D.Root (w.V i) s then h.choose else 0

theorem Well.rate_spec {v : D.Well} {i : Bool} (h : ∃ s, D.Root (v.V i) s) :
    D.Root (v.V i) (v.rate i) := by rw [Well.rate,dite_eq_left h];exact h.choose_spec

namespace AxisLimit
variable (h : AxisLimit w u)
include h

theorem both (i : Bool) :
    ∀ᶠ n in atTop, StrictFrequency (D.task (w n).ε (w n).β) ((w n).site i) := by
  obtain ⟨b⟩ := D.bounds
  obtain ⟨m⟩ := b.margin
  filter_upwards [(Bounds.valid_small m).on_seq h.small] with n hn
  exact hn.strict (mem_wells_iff.mpr ⟨_,((w n).at_site i).1⟩)

theorem positive_scalar (i : Bool) : ∀ᶠ n in atTop, 0 < D.scalar ((w n).V i) 0 := by
  have ht := h.frame_limit i
  have hu := (ht.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ)))).eventually D.nearby
  have hv := (D.read.continuous.tendsto _).comp (branch_limit ht tendsto_const_nhds)
  rw [D.read_axis] at hv
  filter_upwards [h.both i,hu,hv.eventually_const_lt one_pos] with n hs he hp
  exact D.scalar_gt ((w n).at_site i) (w n).model ((w n).lin i) hs he.1 hp

theorem roots (i : Bool) :
    ∀ᶠ n in atTop, D.Root ((w n).V i) ((w n).rate i) := by
  filter_upwards [(h.frame_limit i).eventually D.root_exists,h.positive_scalar i] with n hn hh
  exact Well.rate_spec (hn ((w n).V_sym i) hh)

theorem rate_small (i : Bool) : Tendsto (fun n => (w n).rate i) atTop (𝓝 0) :=
  Root.tends (h.roots i) (h.frame_limit i)

theorem nearest (i : Bool) :
    ∀ᶠ n in atTop, Nearest (D.task (w n).ε (w n).β) ((w n).site i) ((w n).rate i) := by
  have ht := h.frame_limit i
  have hs := h.rate_small i
  have hn := hs.neg
  rw [neg_zero] at hn
  have hf := vector_limit ht hn hs
  filter_upwards [h.roots i,Metric.tendsto_nhds.mp ht _ D.width_pos,
    Metric.tendsto_nhds.mp hf _ D.width_pos,hs.eventually_lt_const D.width_pos]
    with n hr hv hh hs
  exact hr.nearest ((w n).at_site i).2.1 hv.le hh.le hs

end AxisLimit

theorem nearest_small (D : Datum g) (i : Bool) :
    ForSmall (D := D) (fun w => Nearest (D.task w.ε w.β) (w.site i) (w.rate i)) :=
  forSmall fun _ h => h.nearest i

end Datum
end HeatSelection.Switch
