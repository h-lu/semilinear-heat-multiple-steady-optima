module

public import HeatProof.LaterPrice

/-!
# Every tied score persists at the destination of the calibrated heat ray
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

variable {W : H g → ℝ} {R : ℝ} {a b : Input g} {f j p q : Path g}
include h


theorem at_destination (hl : ValueLimit w.task W) (hr : R < K) (hu : BoundedBy u R)
    (hv : v ∈ critical w.task)
    (he : (W u : EReal) = HeatSelection.d w.task u v + (W v : EReal)) :
    let z := (w.point (h.destination u)).1
    (W z : EReal) = HeatSelection.d w.task z v + (W v : EReal) := by
  obtain ⟨a,f,hf⟩ := h.calibrated_ray hl hr hu
  have ht := h.calibrated_limit hl hr hu hf
  obtain ⟨F,V,Y,r,hF,hy,hj,hq,hd⟩ := hl.price_sequence w.model hv he
  obtain ⟨S,hs,hc⟩ := hl.towards w.model hy hj hq hd
  have ha (n : ℕ) : ∃ k ≥ n, (n:ℝ) ≤ F k ∧ dist (f n) (Y k n) < Interpolation.mesh n := by
    obtain ⟨C,hC⟩ := hc n
    obtain ⟨b,j,hj,σ,hσ,hm⟩ := hl.towards_prefix w.model hy hF hq hd (Nat.cast_nonneg n) hC
    rw [← h.calibration_point hl hr hu (hf n (Nat.cast_nonneg n)) hj
      (Nat.cast_nonneg n) le_rfl le_rfl] at hm
    obtain ⟨m,h₁,h₂,h₃⟩ := ((hσ.tendsto_atTop.eventually (eventually_ge_atTop n)).and
      (((hF.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop (n:ℝ))).and
        (Metric.tendsto_nhds.mp hm _ (Interpolation.mesh_pos n)))).exists
    exact ⟨σ m,h₁,h₂,by rw [dist_comm];exact h₃⟩
  choose k hk hi hm using ha
  exact hl.later_price w.model hv hy hs hj hq hd (tendsto_atTop_mono hk tendsto_id) hi
    ((ht.comp tendsto_natCast_atTop_atTop).congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hm n).le) Interpolation.mesh_tendsto))

end Prepared

end Settings

end Datum
end HeatSelection.Switch
