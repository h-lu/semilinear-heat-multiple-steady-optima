module

public import HeatProof.MotionExtraction

/-!
# Entire solutions arising from translated optimality systems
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


def pull (s : ℕ → ℝ) (U : ℕ → ℝ → E g) (n : ℕ) (r : ℝ) := U n (s n+r)

def gate (p : Mode g) (W : ℕ → D.Well) (T : ℕ → ℝ) (n : ℕ) := T n-p.lag (W n)

structure Transit (W : ℕ → D.Well) (K : ℝ) (T : ℕ → ℝ) (U : ℕ → ℝ → E g) : Prop where
  small : Small W
  finite : ∀ n, (W n).Shot K (T n) (U n)

namespace Transit
variable (h : Transit W K T U)
include h

theorem subseq (hσ : StrictMono σ) : Transit (W ∘ σ) K (T ∘ σ) (U ∘ σ) :=
  ⟨h.small.subseq hσ,fun _ => h.finite _⟩

theorem data : Tendsto (fun n => (W n).params.data) atTop (𝓝 D.reference.data) :=
  (show Tendsto (fun n => (W n).ε) atTop (𝓝 0) from h.small).prodMk_nhds
    (h.small.beta.prodMk_nhds h.small.level)

theorem slim : ∀ᶠ n in atTop, (W n).Slim := (slim_small D).on_seq h.small

omit h in
theorem times (hs : Tendsto s atTop atTop)
    (ht : Tendsto (fun n => T n-s n) atTop atTop) (a b : ℝ) :
    ∀ᶠ n in atTop, Icc a b ⊆ (fun r => s n+r) ⁻¹' Icc 0 (T n) := by
  filter_upwards [hs.eventually (eventually_ge_atTop (-a)),
    ht.eventually (eventually_ge_atTop b)] with n hn hk r hr
  exact ⟨by linarith only [hn,hr.1],by linarith only [hk,hr.2]⟩

theorem exhaust (hs : Tendsto s atTop atTop)
    (ht : Tendsto (fun n => T n-s n) atTop atTop)
    (he : ∀ᶠ n in atTop, s n ≤ gate p W T n) :
    Params.Exhaust univ (fun n => (W n).params) (pull s U) := by
  intro a b _ _
  refine ⟨envelope D K+surge D p b,?_⟩
  filter_upwards [times hs ht a b,h.slim,he] with n hi hn hk
  refine ⟨(((h.finite n).motion.translate (s n)).mono hi),fun r hr => ?_⟩
  apply ((h.finite n).bound hn p (t := s n+r) (hi hr)).trans
  refine add_le_add le_rfl (surge_mono D p ?_)
  unfold gate at hk
  linarith only [hk,hr.2]

theorem extract (hs : Tendsto s atTop atTop)
    (ht : Tendsto (fun n => T n-s n) atTop atTop)
    (he : ∀ᶠ n in atTop, s n ≤ gate p W T n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ X, D.reference.Motion univ X ∧
      OnIntervals univ (pull (s ∘ σ) (U ∘ σ)) X :=
  (h.exhaust p hs ht he).entire h.data

theorem behind (hs : Tendsto s atTop atTop)
    (he : Tendsto (fun n => gate p W T n-s n) atTop atTop)
    (hl : OnIntervals univ (pull s U) X) (r : ℝ) :
    ‖X r‖ ≤ envelope D K := by
  have ht := tendsto_atTop_mono (f := fun n => gate p W T n-s n)
    (g := fun n => T n-s n) (fun n => sub_le_sub_right (sub_le_self _ (p.lag_nn _)) _) he
  have hz : Tendsto (fun n => p.lag (W n)-(T n-(s n+r))) atTop atBot := by
    refine tendsto_atBot.2 fun c => ?_
    filter_upwards [he.eventually (eventually_ge_atTop (r-c))] with n hn
    unfold gate at hn
    linarith only [hn]
  rw [← add_zero (envelope D K)]
  apply le_of_tendsto_of_tendsto ((hl.pointwise (mem_univ r)).norm)
    (((surge_zero D p).comp hz).const_add _)
  filter_upwards [times hs ht r r,h.slim] with n hn hk
  exact (h.finite n).bound hk p (t := s n+r) (hn (left_mem_Icc.mpr le_rfl))

end Transit

end Datum.Well
end HeatSelection.Switch
