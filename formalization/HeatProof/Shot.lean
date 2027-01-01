module

public import HeatProof.ResponseBounds

/-!
A finite boundary value problem obeyed by all global optima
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
variable {D : Datum g} (w : D.Well) {T R s t : ℝ} {x : H g} {y p : Path g} {u : Input g}


variable {K A B : ℝ} {X : ℝ → E g}

structure Shot (K T : ℝ) (X : ℝ → E g) : Prop where
  time : 0 ≤ T
  nn : 0 ≤ K
  state : BoundedBy (X 0).1 K
  adjoint : (X T).2 = w.terminal
  motion : w.params.Motion (Icc 0 T) X
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, PairBound (X t) M

open Bounds

theorem terminal_bound : BoundedBy w.terminal (ceilingN D/w.ε) := by
  filter_upwards [base_ae D.test w.ε w.l,n_upper w] with ξ ha hb
  rw [terminal,ha,abs_of_nonneg (mul_nonneg (div_nonneg w.l_pos.le w.ep.le) (D.pos _)),
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hb w.ep.le

theorem shot_of_system {w : D.Well} (h : System w.model T x u y p R)
    (hr : 0 ≤ R) (hk : 0 ≤ K) (hx : BoundedBy x K) : w.Shot K T (w.optPath y p) := by
  have h₁ := ceilingN_pos D
  have h₂ := w.ep
  refine ⟨h.state.1,hk,by simpa only [optPath,h.state.2.2.2.1] using hx,
    by simp [optPath,h.adj.2.1],opt_motion h,ceilingN D/w.ε + R,by positivity,fun t ht => ?_⟩
  exact ⟨(h.stateBound t ht).mono (le_add_of_nonneg_left (by positivity)),
    w.terminal_bound.sub (h.adjBound t ht)⟩

theorem optimal_shot (hk : 0 ≤ K) (hx : BoundedBy x K) (ho : Optimal w.task T x u y) :
    ∃ p, Adjoint w.task T y p ∧ (∃ v, Represents T u p v) ∧
      w.Shot K T (w.optPath y p) ∧ ∀ᵐ t ∂dt 0 T, cut (du_le_dx D.hg) (w.optPath y p t).2 = u t := by
  obtain ⟨_,hr,hh⟩ := w.model.optimal_system hk
  obtain ⟨p,hp⟩ := hh hx ho
  exact ⟨p,hp.adj,hp.represent,shot_of_system hp hr hk hx,hp.input.mono fun _ h => w.input_eq h⟩

namespace Shot
variable {w} (h : w.Shot K T X)
include h

theorem forward (ht : t ∈ Icc 0 T) :
    Response t (X 0).1 (w.params.drive ∘ X) (firstPart X) := by
  have he := h.motion.state (Icc_subset_Icc_right ht.2) ht.1
  have hv (f : Path g) : offset 0 f = f := funext fun r => by simp [offset]
  simpa only [sub_zero,hv] using he

theorem backward (ht : t ∈ Icc 0 T) :
    Response (T-t) w.terminal (backwards T (w.params.load ∘ X)) (backwards T (lastPart X)) := by
  rw [← h.adjoint]
  exact h.motion.adjoint (Icc_subset_Icc_left ht.1) ht.2

end Shot

end Datum.Well
end HeatSelection.Switch
