module

public import HeatProof.SampleBound

/-!
# The normalized physical variations associated to the two choices of cut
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


def start (L : ℝ) (t : ℝ) := u.J (t-L)

structure Starts (u : Sample m d a δ τ θ) (K L : ℝ) : Prop where
  arc : ∃ F, Variation D K u.w.ε (Icc 0 (L+u.s)) (u.start L) F
  bound : ∀ r ∈ Icc 0 L, ‖u.start L r‖ ≤ 1
  norm : (∃ r ∈ Icc 0 L, ‖u.start L r‖ = 1) ∨ ‖u.Z 0‖ = 1

structure Ends (u : Sample m d a δ τ θ) (K L : ℝ) (p : Mode g) : Prop where
  arc : ∃ F, Variation D K u.w.ε (Icc u.s (p.lag u.w+L)) u.J F
  terminal : (u.J (p.lag u.w+L)).2 = 0
  norm : ‖u.J 0‖ = 1 ∨ ‖u.Z 0‖ = 1

theorem initial_variation (hs : Tendsto (fun n => (U n).s) atTop atTop)
    (hw : Small (fun n => (U n).w)) (hl : ∀ n, (U n).Starts K L)
    (hb : Mild U) (hL : 0 ≤ L) :
    ∃ M, BoundedVariation (fun n => (U n).w) K M (Ici 0) (fun n => (U n).start L) := by
  obtain ⟨M,hM,hm⟩ := hb.physical
  refine ⟨M,hw,zero_le_one.trans hM,?_⟩
  intro s hs' t ht hst
  filter_upwards [hm t,hs.eventually (eventually_ge_atTop t)] with n hn hk
  have hj : 0 ≤ s := hs'
  have hu : t ≤ (U n).s := hk
  obtain ⟨F,hf⟩ := (hl n).arc
  refine ⟨⟨F,hf.mono (Icc_subset_Icc hj (by linarith only [hu,hL]))⟩,?_⟩
  intro r hr
  rcases le_total r L with h|h
  · exact ((hl n).bound r ⟨hj.trans hr.1,h⟩).trans hM
  have hr' : r-L ≤ t := (sub_le_self _ hL).trans hr.2
  exact hn (r-L) (by rw [uIcc_of_le ((hj.trans hst).trans hu)]
                     exact ⟨sub_nonneg.mpr h,hr'.trans hu⟩)
    (by rw [abs_of_nonneg (sub_nonneg.mpr h)];exact hr')

theorem final_variation (hs : Tendsto (fun n => (U n).s) atTop atBot)
    (hw : Small (fun n => (U n).w)) (hl : ∀ n, (U n).Ends K L p)
    (hb : Mild U) (hL : 0 ≤ L) :
    (∃ M, BoundedVariation (fun n => (U n).w) K M (Iic 0) (fun n => (U n).J)) ∧
      FreeEnd (fun n => (U n).w) K L p (fun n => (U n).J) := by
  obtain ⟨M,hM,hm⟩ := hb.physical
  refine ⟨⟨M,hw,zero_le_one.trans hM,?_⟩,?_⟩
  · intro s hs' t ht hst
    filter_upwards [hm (-s),hs.eventually (eventually_le_atBot s)] with n hn hk
    have hj : t ≤ 0 := ht
    obtain ⟨F,hf⟩ := (hl n).arc
    refine ⟨⟨F,hf.mono (Icc_subset_Icc hk (hj.trans (add_nonneg (p.lag_nn _) hL)))⟩,?_⟩
    intro r hr
    have hr' := hr.2.trans hj
    exact hn r (by rw [uIcc_of_ge (hk.trans (hst.trans hj))]; exact ⟨hk.trans hr.1,hr'⟩)
      (by rw [abs_of_nonpos hr'];exact neg_le_neg hr.1)
  filter_upwards [hs.eventually (eventually_le_atBot 0)] with n hn
  obtain ⟨F,hf⟩ := (hl n).arc
  exact ⟨⟨F,hf.mono (Icc_subset_Icc_left hn)⟩,(hl n).terminal⟩

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
