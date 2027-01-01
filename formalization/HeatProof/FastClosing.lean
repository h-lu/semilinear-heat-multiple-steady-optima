module

public import HeatProof.ArcProjection

/-!
# Periodic solution on the complementary subspace
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}


theorem projected_return (ht : 0 < t) (h : ClosedArc (D.ref+D.center) t X f)
    (hf : FastOn D (Icc 0 t) f) :
    ClosedArc D.ref t X f ∧ FastOn D (Icc 0 t) X := by
  have hu := h.1.move D.ref
  rw [add_sub_cancel_left] at hu
  have hv := hu.vel Subset.rfl
  have hz : ∀ r ∈ Icc 0 t, D.velCoord (X r) = 0 := by
    apply scalar_return (hv.congr _) ht (by rw [h.2])
    filter_upwards [dt_ae_closed 0 t] with r hr
    simp [D.center_eq,(hf _ hr).2]
  have hp := hu.pos Subset.rfl
  have he : ∀ r ∈ Icc 0 t, D.posCoord (X r) = 0 := by
    apply scalar_return (hp.congr _) ht (by rw [h.2])
    filter_upwards [dt_ae_closed 0 t] with r hr
    simp [D.center_eq,(hf _ hr).1,hz r hr]
  refine ⟨⟨hu.congr (fun _ _ => rfl) ?_,h.2⟩,fun r hr => ⟨he r hr,hz r hr⟩⟩
  intro r hr
  simp [D.center_eq,hz r hr,he r hr]

theorem fast_null (ht : 0 < t) (h : ClosedArc D.ref t X 0)
    (ho : FastOn D (Icc 0 t) X) : EqOn X 0 (Icc 0 t) := by
  obtain ⟨_,_,he⟩ := trace_control D
  have hz := he ht h ho (le_refl 0) (by simp)
  simp at hz
  obtain ⟨d⟩ := decay_exists D
  intro r hr
  have hi := d.bound h.1 ho Subset.rfl hr (le_refl 0) (by simp)
  simpa [h.2,hz] using hi

theorem fast_periodic (ht : 0 < t) (hc : ContinuousOn f (Icc 0 t))
    (hf : FastOn D (Icc 0 t) f) :
    ∃ X, ClosedArc D.ref t X f ∧ FastOn D (Icc 0 t) X := by
  have hk : ∀ x, ClosedArc (D.ref+D.center) t x 0 → EqOn x 0 (Icc 0 t) := by
    intro x h
    obtain ⟨hy,ho⟩ := projected_return ht h
      (fun r _ => by simp [Datum.IsFast])
    exact fast_null ht hy ho
  obtain ⟨X,hX⟩ := Window.fredholm D.hg ht hk hc
  exact ⟨X,projected_return ht hX hf⟩

end Spectral
end HeatSelection.Switch
