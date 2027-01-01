module

public import HeatProof.CutLimits

/-!
# Extraction of the limiting entry and exit of actual optima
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


variable {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g}

theorem Runs.extract {h : P.Prepared w} (i : h.Runs F Z) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x y : Spectral.Phase,
      Tendsto (fun n => h.left (F (σ n)) (Z (σ n))) atTop (𝓝 x) ∧
      Tendsto (fun n => h.right (F (σ n)) (Z (σ n))) atTop (𝓝 y) := by
  let z (n : ℕ) := (h.left (F n) (Z n),h.right (F n) (Z n))
  have hh (n : ℕ) : z n ∈ Metric.closedBall 0 h.h.extent := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact max_le (i.frame n).left_inside (i.frame n).right_inside
  obtain ⟨p,_,σ,hσ,hp⟩ := (isCompact_closedBall _ _).tendsto_subseq hh
  exact ⟨σ,hσ,_,_,hp.fst_nhds,hp.snd_nhds⟩

theorem runs_of_frequent {Q : ℝ → (ℝ → E g) → Prop}
    (hq : ∃ᶠ T : ℝ in atTop, ∃ X, h.Frame T X ∧ Q T X) :
    ∃ F Z, h.Runs F Z ∧ ∀ n, Q (F n) (Z n) := by
  choose F hf Z hz hm using fun n : ℕ => frequently_atTop.mp hq n
  exact ⟨F,Z,⟨tendsto_atTop_mono hf tendsto_natCast_atTop_atTop,hz⟩,hm⟩

def Match (u : H g) (x y : Spectral.Phase) : Prop :=
  ∃ F Z, h.Runs F Z ∧ (∀ n, (Z n 0).1 = u) ∧
    Tendsto (fun n => h.left (F n) (Z n)) atTop (𝓝 x) ∧
    Tendsto (fun n => h.right (F n) (Z n)) atTop (𝓝 y)

theorem matched (hu : BoundedBy u K) : ∃ x y, h.Match u x y := by
  have hh : ∀ᶠ T in atTop, ∃ X, h.Frame T X ∧ (X 0).1 = u := by
    filter_upwards [h.frames,eventually_ge_atTop (0:ℝ)] with T hf ht
    obtain ⟨X,hx,he⟩ := w.best_exists P.nn hu ht
    exact ⟨X,hf X hx,he⟩
  obtain ⟨F,Z,i,hi⟩ := h.runs_of_frequent hh.frequently
  obtain ⟨σ,hσ,x,y,hx,hy⟩ := i.extract
  exact ⟨x,y,_,_,i.subseq hσ,fun n => hi (σ n),hx,hy⟩

theorem origin (P : Settings D K) : BoundedBy (0 : H g) K := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ hξ
  rw [hξ,Pi.zero_apply,abs_zero]
  exact P.nn

def trace (u : H g) : Spectral.Phase := by
  classical
  exact if hu : BoundedBy u K then (h.matched hu).choose else 0

def goal := (h.matched (origin (P := P))).choose_spec.choose

theorem selected (hu : BoundedBy u K) : h.Match u (h.trace u) h.goal := by
  classical
  obtain ⟨F,Z,i,hi,hx,hy⟩ := (h.matched hu).choose_spec.choose_spec
  obtain ⟨G,W,j,_,_,hz⟩ := (h.matched (origin (P := P))).choose_spec.choose_spec
  unfold trace goal
  rw [dite_eq_left hu,← i.right_unique j hy hz]
  exact ⟨F,Z,i,hi,hx,hy⟩

end Prepared

end Settings

end Datum
end HeatSelection.Switch
