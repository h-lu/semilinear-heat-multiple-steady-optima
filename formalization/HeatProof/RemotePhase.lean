module

public import HeatProof.InteriorPhase

/-!
# Remote smallness for the two low-energy central trajectories at the late cut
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

variable {η c : ℝ}


theorem low_pair (f : u.h.Flat η) (hR : 0 < R) (hc : c = R/(2*ratio m))
    (hw : u.w.d ≤ c/2) {A : ℝ} (ha : 0 < A) (hb : 1 < A*(c*pace m c))
    (hi : Icc (t-A) (t+A) ⊆ uIcc 0 u.s)
    (hx : |u.h.energy u.x| ≤ min (hurdle m c) (D.inertia/4*(R/2)^2))
    (hy : |u.h.energy u.y| ≤ min (hurdle m c) (D.inertia/4*(R/2)^2)) :
    ‖u.h.flight u.x t‖ ≤ R ∧ ‖u.h.flight u.y t‖ ≤ R := by
  have hh (x : Spectral.Phase) (l : u.h.Leg (uIcc 0 u.s) (u.h.flight x))
      (he : |u.h.energy x| ≤ min (hurdle m c) (D.inertia/4*(R/2)^2)) :
      ‖u.h.flight x t‖ ≤ R := by
    have ht := hi (show t ∈ Icc (t-A) (t+A) from
      ⟨sub_le_self _ ha.le,le_add_of_nonneg_right ha.le⟩)
    have hv := l.conserve ht left_mem_uIcc
    rw [flight_zero] at hv
    apply l.central_small f hR hc hw ha hb hi
    · rw [hv];exact (abs_le.mp (le_min_iff.mp he).1).1
    rw [hv];exact (le_abs_self _).trans (le_min_iff.mp he).2
  exact ⟨hh u.x u.pair.first.central hx,hh u.y u.pair.second.central hy⟩

theorem far_pair (hs : Tendsto (fun n => (U n).s) atTop atBot)
    (hw : Small (fun n => (U n).w)) (hk : ∀ n, (U n).RegularCut c)
    (hx : Tendsto (fun n => (U n).h.energy (U n).x) atTop (𝓝 0))
    (hy : Tendsto (fun n => (U n).h.energy (U n).y) atTop (𝓝 0))
    (L : ℝ) (hR : 0 < R) :
    ∃ t ≤ L, ∀ᶠ n in atTop, ‖(U n).h.flight (U n).x t‖ ≤ R ∧
      ‖(U n).h.flight (U n).y t‖ ≤ R := by
  let q := R/(2*ratio m)
  have hq : 0 < q := div_pos hR (mul_pos two_pos (ratio_pos _))
  have ha := mul_pos hq (pace_pos m hq)
  let A := 2/(q*pace m q)
  have hA : 0 < A := div_pos two_pos ha
  have hb : 1 < A*(q*pace m q) := by rw [show A*_ = 2 from div_mul_cancel₀ _ ha.ne'];norm_num
  let t := min L (-A)
  have hd : ForSmall (D := D) (fun w => w.d ≤ q/2) :=
    forSmall (fun _ h => h.scale.eventually_le_const (half_pos hq))
  have hh := D.inertia_pos
  have hp := lt_min (hurdle_pos m hq) (show 0 < D.inertia/4*(R/2)^2 by positivity)
  have hx' := hx.abs
  have hy' := hy.abs
  rw [abs_zero] at hx' hy'
  refine ⟨t,min_le_left _ _,?_⟩
  filter_upwards [hs.eventually (eventually_le_atBot (t-A)),hd.on_seq hw,
    hx'.eventually_le_const hp,hy'.eventually_le_const hp] with n hn hd' hx₁ hy₁
  obtain ⟨η,f⟩ := (hk n).flat
  have ht : t ≤ -A := min_le_right _ _
  apply (U n).low_pair f hR rfl hd' hA hb _ hx₁ hy₁
  rw [uIcc_of_ge (by linarith only [hn,ht,hA] : (U n).s ≤ 0)]
  exact Icc_subset_Icc hn (by linarith only [ht])

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
