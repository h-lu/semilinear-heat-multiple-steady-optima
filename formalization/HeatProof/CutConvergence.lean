module

public import HeatProof.SelectedEntry

/-!
# Horizon quantifiers for the reduced boundary data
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


theorem around (hu : BoundedBy u K) {A B : Set Spectral.Phase} (ha : A ∈ 𝓝 (h.trace u))
    (hb : B ∈ 𝓝 h.goal) :
    ∀ᶠ T in atTop, ∀ X, h.Frame T X → (X 0).1 = u → h.left T X ∈ A ∧ h.right T X ∈ B := by
  apply h.on_runs hu
  exact fun _ _ _ _ hx hy => (hx.eventually ha).and (hy.eventually hb)

theorem ending {A : Set Spectral.Phase} (ha : A ∈ 𝓝 h.goal) :
    ∀ᶠ T in atTop, ∀ X, h.Frame T X → h.right T X ∈ A := by
  by_contra hh
  rw [not_eventually] at hh
  push Not at hh
  obtain ⟨F,Z,i,hi⟩ := h.runs_of_frequent (Q := fun T X => h.right T X ∉ A) hh
  obtain ⟨σ,hσ,x,y,_,hy⟩ := i.extract
  obtain ⟨G,W,j,_,_,hy'⟩ := h.selected (origin P)
  rw [(i.subseq hσ).right_unique j hy hy'] at hy
  obtain ⟨n,hn⟩ := (hy.eventually ha).exists
  exact hi (σ n) hn

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem left_lim (hu : ∀ n, (Z n 0).1 = u) :
    Tendsto (fun n => h.left (F n) (Z n)) atTop (𝓝 (h.trace u)) := by
  intro A ha
  rw [mem_map]
  have hh : BoundedBy u K := hu 0 ▸ (i.frame 0).best.state
  filter_upwards [i.long.eventually (h.around hh ha univ_mem)] with n hn
  exact (hn _ (i.frame n) (hu n)).1

theorem right_lim : Tendsto (fun n => h.right (F n) (Z n)) atTop (𝓝 h.goal) := by
  intro A ha
  rw [mem_map]
  filter_upwards [i.long.eventually (h.ending ha)] with n hn
  exact hn _ (i.frame n)

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
