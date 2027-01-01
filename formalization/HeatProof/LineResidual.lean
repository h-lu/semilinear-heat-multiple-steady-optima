module

public import HeatProof.ResidualEnergy

/-!
# Uniform closure of the straight line estimate for the two tuned equilibria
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
namespace Datum.Bounds
variable {D : Datum g} {b : Bounds D} {w : D.Well} {d : Decay D} {a δ z : ℝ}

def extent (b : Bounds D) := size g + b.top*size g

theorem extent_pos (b : Bounds D) : 0 < b.extent :=
  add_pos (size_pos D.hg) (mul_pos b.top_pos (size_pos D.hg))

namespace Fits
variable (h : b.Fits w)
include h

theorem pair_sup : PairBound w.pair b.extent := by
  have hi := size_pos D.hg
  have hj := b.top_pos
  have hv : BoundedBy w.R (b.top*size g) := by
    rw [← h.unit]
    filter_upwards [h.ratio w.A,h.bounds,w.A_sup] with ξ hr hq ha
    rw [hr,abs_mul]
    exact mul_le_mul hq.2 ha (abs_nonneg _) hj.le
  exact ⟨w.A_sup.mono (le_add_of_nonneg_right (mul_nonneg hj.le hi.le)),
    hv.mono (le_add_of_nonneg_left hi.le)⟩

theorem pair_size : ‖w.pair‖ ≤ b.extent := by
  have hi := size_pos D.hg
  have hj := b.top_pos
  have hv : ‖w.R‖ ≤ b.top*size g := by
    rw [← h.unit]
    exact (Local.act_size h.ratio (h.bounds.mono (fun _ hh => hh.2)) w.A).trans
      (mul_le_mul_of_nonneg_left w.A_norm hj.le)
  exact Local.Component.both w.A_norm hv

theorem chord_inside (hz : |z| * b.extent ≤ a) : PairBound (w.chord z) a :=
  (h.pair_sup.smul z).mono hz

theorem chord_residual (hp : w.Fitted d a δ) (hz : |z| * b.extent ≤ a) :
    ‖w.residual z‖ ≤ (3*b.extent^2*w.params.K a) * |z*(z-w.d)| := by
  have ht := hp.derivative.double_bound h.pair_sup w.d_pos z
  change ‖hp.graph.field (w.chord z)-_‖ ≤ _ at ht
  rw [← w.point_scale] at ht
  rw [hp.toValid.agree (h.chord_inside hz),hp.field] at ht
  apply ht.trans
  have hm := w.params.K_nn hp.positive.le
  have hb := b.extent_pos
  linarith only [mul_le_mul_of_nonneg_left h.pair_size
    (show 0 ≤ w.params.K a*b.extent * |z*(z-w.d)| by positivity)]

theorem line_error (hp : w.Fitted d a δ) (hz : |z| * b.extent ≤ a)
    (hy : hp.toValid.inside (coords D (w.chord z))) :
    |hp.toValid.energy (coords D (w.chord z))-w.params.hamilton (w.chord z) (w.residual z)| ≤
      Params.Valid.errorFactor d δ*(3*b.extent^2*w.params.K a)^2*(z*(z-w.d))^2 := by
  have he := hp.toValid.residual_energy (w.chord_dynamics z) (h.chord_inside hz) (hp.toValid.local_bound hy)
  have hi := pow_le_pow_left₀ (norm_nonneg _) (h.chord_residual hp hz) 2
  rw [mul_pow,sq_abs] at hi
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hi (Params.Valid.errorFactor_pos _ hp.pos).le)

end Fits

end Datum.Bounds
end HeatSelection.Switch
