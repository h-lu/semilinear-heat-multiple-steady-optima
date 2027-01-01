module

public import HeatProof.Delete

/-!
# Control of state peaks by observation of two neighbouring intervals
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

theorem Heat.energy (hy : Heat P T x u y) (hp : Model P)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    gap g * ‖y b‖^2 + gap g ^ 2 * (∫ r, ‖y r‖^2 ∂dt a b) ≤
      gap g * ‖y a‖^2 + 2 * action P u y a b := by
  have h := hy.part hp.geometry ha hab hb
  have hi := h.dissipation ((Steady.zero hp).heat hp.geometry h.1) hp (right_mem_Icc.mpr h.1)
  simp only [sub_zero,offset_end] at hi
  rw [show (∫ r, ‖offset a y r‖ ^ 2 ∂dt 0 (b-a)) = _ from
    part_integral (fun r => ‖y r‖^2) a b] at hi
  have he := h.effort_le hp
  rw [part_cost] at he
  have hg := gap_pos hp.geometry
  have H := mul_le_mul_of_nonneg_left hi hg.le
  rw [mul_add (gap g) (‖y a‖^2),mul_div_cancel₀ _ hg.ne'] at H
  linarith only [H,he]

theorem Heat.action_mono (hy : Heat P T x u y) (hp : Model P)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (ht : t ≤ T) :
    action P u y a b ≤ action P u y a t := by
  rw [← hy.action_add hp ha hab hbt ht]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => hp.running_nonneg _ _)

theorem Heat.peak_bound (hy : Heat P T x u y) (hp : Model P)
    (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : b ≤ T) :
    gap g * ‖y t‖^2 ≤ gap g * ‖y a‖^2 + 2 * action P u y a b := by
  apply le_trans _ ((hy.energy hp ha hat (htb.trans hb)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (hy.action_mono hp ha hat htb hb) zero_le_two) _))
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _))

theorem Heat.small_phase (hy : Heat P T x u y) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ T) (hc : 0 ≤ M)
    (hi : (∫ r, ‖y r‖^2 ∂dt a b) ≤ (b-a) * M^2) :
    ∃ t ∈ Icc a b, ‖y t‖ ≤ M := by
  have hcon := (hy.2.2.1.mono (Icc_subset_Icc ha hb)).norm
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hcon
  have hlt : (b-a)*‖y t‖^2 ≤ ∫ r, ‖y r‖^2 ∂dt a b := by
    rw [← dt_univ hab.le,← smul_eq_mul,← integral_const]
    refine integral_mono_ae (integrable_const _) (hcon.pow 2).integrableOn_Icc ?_
    filter_upwards [dt_ae_closed a b] with r hr
    exact pow_le_pow_left₀ (norm_nonneg _) (hm hr) _
  exact ⟨t,ht,(sq_le_sq₀ (norm_nonneg _) hc).mp
    (le_of_mul_le_mul_left (hlt.trans hi) (sub_pos.mpr hab))⟩

variable {α : ℝ}

theorem Heat.small_cut (hy : Heat P T x u y) (hp : Model P) (hs : StateBound y T S)
    (hs' : ‖target hp‖ ≤ S) (he : cost P T u y - value P T x ≤ E)
    (hα : 0 ≤ α) (hL : gap g + 2 + 24*replayFactor P ≤ gap g ^ 2 * L * α^2)
    (hS : E + 2*L*running P 0 0 ≤ S^2)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (hl : b-a = L) :
    ∃ t ∈ Icc a b, ‖y t‖ ≤ α*S := by
  have h₀ := hs.nonneg hy.1
  have hg := gap_pos hp.geometry
  have hr := hp.running_nonneg 0 0
  have h₁ := hs _ ⟨ha,hab.le.trans hb⟩
  have hd := hy.delete hp hs hs' he ha hab.le hb h₁ (Or.inr (hs _ ⟨ha.trans hab.le,hb⟩))
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) hg.le
  have hi := hy.energy hp ha hab.le hb
  apply hy.small_phase ha hab hb (mul_nonneg hα h₀)
  apply le_of_mul_le_mul_left _ (pow_pos hg 2)
  have hL₀ : 0 ≤ L := hl ▸ sub_nonneg.mpr hab.le
  rw [hl] at hd ⊢
  linarith only [hS,hd,h₂,hi,mul_nonneg hg.le (sq_nonneg ‖y b‖),mul_nonneg hL₀ hr,
    mul_le_mul_of_nonneg_right hL (sq_nonneg S)]

end HeatSelection
