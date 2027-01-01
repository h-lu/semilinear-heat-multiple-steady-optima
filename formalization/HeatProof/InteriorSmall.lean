module

public import HeatProof.EntireRigidity

/-!
# Uniform interior smallness in the state space for every shot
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
namespace Datum.Well
open Bounds
variable {D : Datum g} {K a b t : ℝ} {W : ℕ → D.Well} {T s : ℕ → ℝ}
    {U : ℕ → ℝ → E g} {X : ℝ → E g} {σ : ℕ → ℕ} (p : Mode g)


theorem interior_norm (D : Datum g) (p : Mode g) (K η : ℝ) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ForSmall (D := D) (fun w =>
      ∀ (T : ℝ) (X : ℝ → E g), w.Shot K T X → ∀ r ∈ Icc L (T-p.lag w-L), ‖X r‖ ≤ η) := by
  by_contra hh
  unfold ForSmall at hh
  push Not at hh
  choose W hw T U hu s hs hn using fun n : ℕ => hh (n+1) (by positivity)
    (1/((n:ℝ)+1)) (by positivity)
  have h : Transit W K T U := ⟨squeeze_zero (fun n => (W n).ep.le) (fun n => (hw n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat,hu⟩
  have hi : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hl : Tendsto s atTop atTop := tendsto_atTop_mono (fun n => (hs n).1) hi
  have hr : Tendsto (fun n => gate p W T n-s n) atTop atTop :=
    tendsto_atTop_mono (fun n => by unfold gate;linarith only [(hs n).2]) hi
  have ht := tendsto_atTop_mono (f := fun n => gate p W T n-s n)
    (g := fun n => T n-s n) (fun n => sub_le_sub_right (sub_le_self _ (p.lag_nn _)) _) hr
  obtain ⟨σ,hσ,X,hX,hx⟩ := h.extract p hl ht
    ((hr.eventually (eventually_ge_atTop 0)).mono fun _ he => sub_nonneg.mp he)
  have hh := (h.subseq hσ).behind p (hl.comp hσ.tendsto_atTop)
    (hr.comp hσ.tendsto_atTop) hx
  rw [bounded_zero hX hh] at hx
  have ht' := (hx.pointwise (mem_univ 0)).norm
  simp only [pull,Function.comp_apply,add_zero,Pi.zero_apply,norm_zero] at ht'
  obtain ⟨n,hb⟩ := (ht'.eventually_lt_const hη).exists
  exact (hn (σ n)).not_ge hb.le

end Datum.Well
end HeatSelection.Switch
