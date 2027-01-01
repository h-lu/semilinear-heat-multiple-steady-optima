module

public import HeatProof.CutExtraction

/-!
# The selected pair for each datum and the common outgoing point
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


def lip (P : Settings D K) := max (2/P.angle) P.e⁻¹

theorem lip_pos (P : Settings D K) : 0 < lip P :=
  (inv_pos.mpr P.epos).trans_le (le_max_right _ _)

theorem trace_lip (hu : BoundedBy u K) (hv : BoundedBy v K) :
    ‖h.trace u-h.trace v‖ ≤ lip P*‖u-v‖ := by
  obtain ⟨F,Z,i,hi,hx,_⟩ := h.selected hu
  obtain ⟨G,W,j,hj,hy,_⟩ := h.selected hv
  exact i.left_bound j (tendsto_const_nhds.congr (fun n => (hi n).symm))
    (tendsto_const_nhds.congr (fun n => (hj n).symm)) hx hy

theorem trace_incoming (hu : BoundedBy u K) : h.h.Incoming (h.trace u) := by
  obtain ⟨F,Z,i,_,hx,_⟩ := h.selected hu
  exact i.incoming hx

theorem trace_room (hu : BoundedBy u K) :
    ‖h.trace u‖+innerSize P.b P.d P.δ P.a P.τ ≤ h.h.extent := by
  obtain ⟨F,Z,i,_,hx,_⟩ := h.selected hu
  exact le_of_tendsto (hx.norm.add_const _) (Eventually.of_forall fun n => (i.frame n).left_room)

theorem goal_room :
    ‖h.goal‖+innerSize P.b P.d P.δ P.a P.τ ≤ h.h.extent := by
  obtain ⟨F,Z,i,_,_,hy⟩ := h.selected (origin P)
  exact le_of_tendsto (hy.norm.add_const _) (Eventually.of_forall fun n => (i.frame n).right_room)

theorem goal_loc : h.h.Located P.out h.goal := by
  obtain ⟨F,Z,i,_,_,hy⟩ := h.selected (origin P)
  exact ⟨ge_of_tendsto hy.fst_nhds (Eventually.of_forall fun n => (i.frame n).loc.1),
    ge_of_tendsto hy.snd_nhds (Eventually.of_forall fun n => (i.frame n).loc.2)⟩

theorem goal_pos : 0 < h.goal.1 := P.opos.trans_le h.goal_loc.1

theorem goal_vel : 0 < h.goal.2 :=
  (div_pos (sq_pos_of_pos P.opos) (mul_pos two_pos (ratio_pos P.m))).trans_le h.goal_loc.2

theorem goal_energy : h.h.energy h.goal = 0 := by
  obtain ⟨F,Z,i,_,_,hy⟩ := h.selected (origin P)
  have hb := le_of_tendsto hy.norm (Eventually.of_forall fun n => (i.frame n).right_inside)
  exact tendsto_nhds_unique ((h.h.energy_deriv hb).continuousAt.tendsto.comp hy)
    (i.energy.congr (fun n => (i.frame n).right_value.symm))

theorem on_runs (hu : BoundedBy u K) {Q : ℝ → (ℝ → E g) → Prop}
    (hq : ∀ F Z, h.Runs F Z → (∀ n, (Z n 0).1 = u) →
      Tendsto (fun n => h.left (F n) (Z n)) atTop (𝓝 (h.trace u)) →
      Tendsto (fun n => h.right (F n) (Z n)) atTop (𝓝 h.goal) →
      ∀ᶠ n in atTop, Q (F n) (Z n)) :
    ∀ᶠ T in atTop, ∀ X, h.Frame T X → (X 0).1 = u → Q T X := by
  by_contra hh
  rw [not_eventually] at hh
  push Not at hh
  obtain ⟨F,Z,i,hi⟩ := h.runs_of_frequent (Q := fun T X => (X 0).1 = u ∧ ¬ Q T X) hh
  obtain ⟨σ,hσ,x,y,hx,hy⟩ := i.extract
  obtain ⟨G,W,j,hj,hx',hy'⟩ := h.selected hu
  have he := (i.subseq hσ).left_bound j
    (tendsto_const_nhds.congr (fun n => (hi (σ n)).1.symm))
    (tendsto_const_nhds.congr (fun n => (hj n).symm)) hx hx'
  rw [sub_self,norm_zero,mul_zero] at he
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp he)] at hx
  rw [(i.subseq hσ).right_unique j hy hy'] at hy
  obtain ⟨n,hn⟩ := (hq _ _ (i.subseq hσ) (fun n => (hi (σ n)).1) hx hy).exists
  exact (hi (σ n)).2 hn

end Prepared

end Settings

end Datum
end HeatSelection.Switch
