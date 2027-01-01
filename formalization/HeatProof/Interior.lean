module

public import HeatProof.Bridge

/-!
# Global tests imply uniform interior convergence on state Hilbert balls
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}
variable {V : ℕ → Input g} {Y : ℕ → Path g} {X : ℕ → H g} {Durs q : ℕ → ℝ}
variable {W : H g → ℝ} {δ : ℝ}

variable {K : Set (H g)} {η : ℝ} {p r l : ℕ → ℝ}

theorem GlobalTests.interior_H (gt : GlobalTests P) (hp : Model P) (R : ℝ) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      ‖x‖ ≤ R → Optimal P T x u y → ∀ t ∈ Icc 0 T, L ≤ min t (T-t) →
        Metric.infDist (y t) (wells P) < η := by
  obtain ⟨W,hW⟩ := hp.has_correction
  obtain ⟨S,_,hs⟩ := hp.optimal_bound R
  obtain ⟨K,hK,hk⟩ := hp.cut_compact R 0 one_pos
  obtain ⟨δ,hδ,h⟩ := gt.bridge hp hW S hK hη
  obtain ⟨M,hM,hm⟩ := hp.visit_window R hδ
  obtain ⟨D,hD,hd⟩ := hW.small_defect hp R hδ
  refine ⟨M+D+2,by positivity,?_⟩
  intro T x u y hx hy t ht hl
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hl
  obtain ⟨a,ha,c,hc,ha'⟩ := hm hx hy (t-1-M) (by linarith) (by linarith)
  obtain ⟨b,hb,z,hz,hb'⟩ := hm hx hy t (by linarith) (by linarith)
  have h₃ : 0 ≤ a := by linarith only [h₁,ha.1,hD]
  have h₄ : a ≤ b := by linarith only [ha.2,hb.1]
  have h₅ : b+D ≤ T := by linarith only [hb.2,h₂]
  have h₆ := (le_add_of_nonneg_right hD).trans h₅
  have h₇ := hd hx hy h₃ h₄ h₅
  rw [defect_part] at h₇
  have hb'' : dist (offset a y (b-a)) z < δ := by rwa [offset_end]
  have hk' : offset a y (t-a) ∈ K := by
    rw [offset_end]
    exact hk hx hy.1 (sub_nonpos.mpr hy.cost_eq.le) _ ⟨by linarith,ht.2⟩
  have H := h (by linarith only [ha.2,hb.1] : 1 ≤ b-a)
    (hy.1.part hp.geometry h₃ h₄ h₆) ((hs hx hy).part h₃ h₄ h₆)
    h₇ c hc ha' z hz hb'' (t-a) ⟨by linarith only [ha.2],sub_le_sub hb.1 (le_refl a)⟩ hk'
  rwa [offset_end] at H

theorem GlobalTests.interior (gt : GlobalTests P) (hp : Model P) : InteriorDistance P := by
  intro R _ η hη
  obtain ⟨L,hL,h⟩ := gt.interior_H hp (R*‖ones g‖) hη
  exact ⟨L,hL,fun _ _ _ hx _ _ hy => h hx.norm_le hy⟩

theorem InteriorDistance.mean (hi : InteriorDistance P) (hp : Model P) : rho P = m P := by
  refine hp.rho_le_m.eq_or_lt.resolve_right (fun hl => ?_)
  obtain ⟨η,c,D,hη,hc,hD,h⟩ := hp.away hl 0 0 le_rfl le_rfl
  obtain ⟨L,hL,h₁⟩ := hi 0 le_rfl η hη
  let T := L+D+L
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨u,y,hy,he⟩ := hp.optimal_exists ht.le 0
  have hx : BoundedBy (0 : H g) 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ hξ
    rw [hξ,Pi.zero_apply,abs_zero]
  have h₂ := h T 0 u y norm_zero.le hy.1 (sub_nonpos.mpr he.le) L (L+D)
    hL.le (le_add_of_nonneg_right hD.le) (le_add_of_nonneg_right hL.le) (by linarith)
  have h₃ : outside (wells P) η L (L+D) y = 0 := by
    rw [outside,show {r ∈ Icc L (L+D) | ∀ a ∈ wells P, η ≤ dist (y r) a} = ∅ from ?_]
    · simp
    apply eq_empty_of_forall_notMem
    rintro r ⟨hr,h₄⟩
    have h₅ := h₁ T ht _ hx u y hy r ⟨hL.le.trans hr.1,hr.2.trans (le_add_of_nonneg_right hL.le)⟩
      (le_min hr.1 (by unfold T;linarith only [hr.2]))
    exact (Metric.le_infDist hp.wells_nonempty |>.mpr fun _ ha => h₄ _ ha).not_gt h₅
  rw [h₃,add_sub_cancel_left] at h₂
  exact (mul_pos hc hD).not_ge h₂

end HeatSelection
