module

public import HeatProof.InteriorSmall

/-!
# Uniform spatial localization up to a fixed distance from the logarithmic terminal layer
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


theorem radius_small (D : Datum g) : ForSmall (D := D)
    (fun w => w.params.radius ≤ D.reference.radius+1) := by
  apply forSmall
  intro W h
  have hl : Tendsto (fun n => (W n).params.data) atTop (𝓝 D.reference.data) :=
    (show Tendsto (fun n => (W n).ε) atTop (𝓝 0) from h.small).prodMk_nhds
      (h.small.beta.prodMk_nhds h.small.level)
  exact (Params.radius_limit hl).eventually_le_const (lt_add_one _)

theorem spatial (w : D.Well) (h : w.Shot K a X)
    (hi : Icc (t-1) (t+1) ⊆ Icc 0 a) (hr : w.params.radius ≤ D.reference.radius+1)
    (hb : 0 ≤ b) (hx : ∀ r ∈ Icc (t-1) (t+1), ‖X r‖ ≤ b) :
    PairBound (X t) (smoothSize g b ((D.reference.radius+1)*b)) := by
  have hp := D.reference.radius_pos
  refine h.motion.arc.spatial D.hg hi (by positivity) hx ?_
  intro r hr'
  rw [total,zero_apply,zero_add,Function.comp_apply]
  exact (w.params.rhs_bound _).trans
    (mul_le_mul hr (hx r hr') (norm_nonneg _) (by positivity))

theorem localize (D : Datum g) (p : Mode g) (K η : ℝ) (hη : 0 < η) :
    ∃ L : ℝ, 1 < L ∧ ForSmall (D := D) (fun w =>
      ∀ (T : ℝ) (X : ℝ → E g), w.Shot K T X → ∀ r ∈ Icc L (T-p.lag w-L),
        ‖X r‖ ≤ η ∧ PairBound (X r) η) := by
  let c := smoothSize g 1 (D.reference.radius+1)
  have hp := D.reference.radius_pos
  have hn := nashFactor_pos g
  have hc : 0 < c := by unfold c smoothSize; positivity
  let d := min η (η/c)
  have hd : 0 < d := lt_min hη (div_pos hη hc)
  obtain ⟨L,hL,hh⟩ := interior_norm D p K d hd
  obtain ⟨e,he,hh⟩ := hh.and (radius_small D)
  refine ⟨L+1,lt_add_of_pos_left _ hL,e,he,?_⟩
  intro w hw T X h t ht
  obtain ⟨hb,hr⟩ := hh w hw
  have hi : Icc (t-1) (t+1) ⊆ Icc L (T-p.lag w-L) :=
    Icc_subset_Icc (by linarith only [ht.1]) (by linarith only [ht.2])
  have hx := fun r h' => hb _ _ h r (hi h')
  refine ⟨(hx t ⟨sub_le_self _ zero_le_one,le_add_of_nonneg_right zero_le_one⟩).trans
    (min_le_left _ _),(w.spatial h (hi.trans (Icc_subset_Icc hL.le
      (by linarith only [hL,p.lag_nn w]))) hr hd.le hx).mono ?_⟩
  have hh' : d*c ≤ η := (le_div_iff₀ hc).mp (min_le_right _ _)
  unfold c smoothSize at hh'
  unfold smoothSize
  linarith only [hh']

end Datum.Well
end HeatSelection.Switch
