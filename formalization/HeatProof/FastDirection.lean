module

public import HeatProof.DirectionRigidity

/-!
# A common entrance direction for all diverging optimal horizons at the zero threshold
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


def Direction (u : H g) (x : Spectral.Phase) : Prop :=
  ∀ ⦃F Z⦄, h.Runs F Z → (∀ n, (Z n 0).1 = u) →
    Tendsto (fun n => ray (h.left (F n) (Z n))) atTop (𝓝 x)

theorem direction (hu : BoundedBy u K) (hs : h.sigma u = 0) :
    ∃ x, h.Direction u x := by
  obtain ⟨G,W,j,hv,_⟩ := h.selected hu
  obtain ⟨x,σ,hσ,hx⟩ := j.ray_extract hv hs
  refine ⟨x,fun F Z i hz => ?_⟩
  apply tendsto_of_subseq_tendsto
  intro f hf
  have l : h.Runs (F ∘ f) (Z ∘ f) := ⟨i.long.comp hf,fun n => i.frame _⟩
  have hw : ∀ n, ((Z ∘ f) n 0).1 = u := fun n => hz _
  obtain ⟨y,τ,hτ,hy⟩ := l.ray_extract hw hs
  have he := (j.subseq hσ).ray_unique (l.subseq hτ) (fun n => hv _) (fun n => hw _) hs hx hy
  exact ⟨τ,he.symm ▸ hy⟩

def energyRatio (x : Spectral.Phase) := h.h.energy x/x.2^2

theorem Departure.ratio {h : P.Prepared w} (hd : h.Departure false x) :
    D.inertia/8 ≤ h.energyRatio x :=
  (le_div_iff₀ (sq_pos_of_pos hd.positive)).mpr hd.energy

theorem Departure.expansion {h : P.Prepared w} (hd : h.Departure false x)
    (hi : ‖x‖ ≤ h.h.extent) :
    |h.h.quadratic false (ray x)-h.h.normalization false*h.energyRatio x| ≤
      h.h.normalization false*h.h.formError*‖x‖*‖ray x‖^2 := by
  have he := h.flat.quadratic_error false hi
  rw [show saddle w false = 0 from rfl,sub_zero] at he
  have hp := hd.positive
  have hh : h.h.quadratic false (ray x) = h.h.quadratic false x/x.2^2 := by
    rw [quadratic,quadratic,ray,map_smul,smul_eq_mul,
      show (x.2⁻¹ • x).1 = x.2⁻¹*x.1 from rfl]
    field_simp
  rw [hh,energyRatio,← mul_div_assoc,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hp)]
  apply (div_le_div_of_nonneg_right he (sq_nonneg _)).trans_eq
  rw [ray,norm_smul_of_nonneg (inv_pos.mpr hp).le]
  field_simp

end Prepared

end Settings

end Datum
end HeatSelection.Switch
