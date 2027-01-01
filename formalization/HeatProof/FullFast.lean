module

public import HeatProof.WindowCauchy

/-!
# Existence on the entire time axis in the complementary subspace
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

namespace Decay
variable (d : Decay D) {δ M K : ℝ}


theorem fast_solve (hδ : 0 ≤ δ) (hz : δ ≤ d.k) (hc : Continuous f)
    (hf : FastOn D univ f) (hg : Growth δ f) :
    ∃ X, Arc D.ref univ X f ∧ FastOn D univ X ∧ Growth δ X := by
  obtain ⟨R,hR,hr⟩ := hg
  obtain ⟨K,hK,hm⟩ := d.finite_window hδ hz
  choose U h ho hb using fun n : ℕ => hm hc hf hr (n+1:ℝ) (by positivity)
  have hu := d.cauchy hδ hz (mul_nonneg hK.le hR) h ho hb
  obtain ⟨X,hX⟩ := windows_limit hu
  have hi (s : ℝ) : ∀ᶠ n : ℕ in atTop, Icc (-s) s ⊆ Icc (-(n+1:ℝ)) (n+1) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop s)] with n hn
    have he : s ≤ (n+1:ℝ) := hn.trans (le_add_of_nonneg_right zero_le_one)
    exact Icc_subset_Icc (neg_le_neg he) he
  have ht (t : ℝ) : Tendsto (fun n => U n t) atTop (𝓝 (X t)) :=
    (hX |t|).tendsto_at (abs_le.mp (le_refl |t|))
  have hj (t : ℝ) : ∀ᶠ n : ℕ in atTop, t ∈ Icc (-(n+1:ℝ)) (n+1) :=
    (hi |t|).mono fun _ he => he (abs_le.mp (le_refl |t|))
  refine ⟨X,Arc.of_windows ?_,?_,K*R,mul_nonneg hK.le hR,?_⟩
  · intro s
    apply Arc.limit (W := fun _ => f) D.hg ((hi s).mono (fun n he => (h n).mono he)) (hX s)
    exact Metric.tendstoUniformlyOn_iff.mpr (fun ε he => Eventually.of_forall
      (fun _ _ _ => by simpa using he))
  · intro t _
    have he := (hj t).mono fun n hn => ho n t hn
    exact ⟨tendsto_nhds_unique_of_eventuallyEq (D.posCoord.continuous.continuousAt.tendsto.comp
      (ht t)) tendsto_const_nhds (he.mono fun _ hh => hh.1),
      tendsto_nhds_unique_of_eventuallyEq (D.velCoord.continuous.continuousAt.tendsto.comp
      (ht t)) tendsto_const_nhds (he.mono fun _ hh => hh.2)⟩
  · intro t
    exact le_of_tendsto (ht t).norm ((hj t).mono fun n hn => hb n _ (abs_le.mpr hn))

end Decay

end Spectral
end HeatSelection.Switch
