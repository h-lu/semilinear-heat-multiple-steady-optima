module

public import HeatProof.Window

/-!
# A state bound uniform in the horizon and all competitors with bounded error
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

variable {α : ℝ}

theorem Heat.cuts (hy : Heat P T x u y) (hp : Model P) (hs : StateBound y T S)
    (hs' : ‖target hp‖ ≤ S) (he : cost P T u y - value P T x ≤ E)
    (hα : 0 ≤ α) (hL : gap g + 2 + 24*replayFactor P ≤ gap g ^ 2 * L * α^2)
    (hS : E + 2*L*running P 0 0 ≤ S^2) (hl : 0 < L) (hx : ‖x‖ ≤ α*S)
    (ht : t ∈ Icc 0 T) :
    ∃ a b, 0 ≤ a ∧ a ≤ t ∧ t ≤ b ∧ b ≤ T ∧ b-a ≤ 2*L ∧
      ‖y a‖ ≤ α*S ∧ (b = T ∨ ‖y b‖ ≤ α*S) := by
  obtain ⟨a,ha,hat,hal,hya⟩ : ∃ a, 0 ≤ a ∧ a ≤ t ∧ t-a ≤ L ∧ ‖y a‖ ≤ α*S := by
    rcases le_total t L with h|h
    · exact ⟨0,le_rfl,ht.1,by simpa using h,hy.2.2.2.1.symm ▸ hx⟩
    obtain ⟨a,ha,hya⟩ := hy.small_cut hp hs hs' he hα hL hS (sub_nonneg.mpr h)
      (sub_lt_self t hl) ht.2 (by ring)
    exact ⟨a,(sub_nonneg.mpr h).trans ha.1,ha.2,by linarith only [ha.1],hya⟩
  rcases le_total T (t+L) with h|h
  · exact ⟨a,T,ha,hat,ht.2,le_rfl,by linarith only [h,hal],hya,Or.inl rfl⟩
  obtain ⟨b,hb,hyb⟩ := hy.small_cut hp hs hs' he hα hL hS ht.1 (lt_add_of_pos_right t hl)
    h (by ring)
  exact ⟨a,b,ha,hat,hb.1,hb.2.trans h,by linarith only [hb.2,hal],hya,Or.inr hyb⟩

theorem Heat.peak_impossible (hy : Heat P T x u y) (hp : Model P) (hs : StateBound y T S)
    (hs' : ‖target hp‖ ≤ S) (he : cost P T u y - value P T x ≤ E)
    (hα : 0 ≤ α) (hα' : α ≤ 1/2) (hα'' : 24*replayFactor P*α ≤ gap g / 4)
    (hL : gap g + 2 + 24*replayFactor P ≤ gap g ^ 2 * L * α^2)
    (hl : 0 < L) (hx : ‖x‖ ≤ α*S) (h₀ : 0 < S)
    (hS : E + 2*L*running P 0 0 ≤ min 1 (gap g/8) * S^2)
    (ht : t ∈ Icc 0 T) (ht' : S = ‖y t‖) : False := by
  have hS₁ := hS.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg S))
  rw [one_mul] at hS₁
  obtain ⟨a,b,ha,hat,htb,hb,hlen,hya,hyb⟩ := hy.cuts hp hs hs' he hα hL hS₁ hl hx ht
  have hd := hy.delete hp hs hs' he ha (hat.trans htb) hb hya hyb
  have hg := gap_pos hp.geometry
  have hm : ‖y a‖ ≤ S/2 :=
    hya.trans (by linarith only [mul_le_mul_of_nonneg_right hα' h₀.le])
  have hi := hy.peak_bound hp ha hat htb hb
  rw [← ht'] at hi
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2) hg.le
  have hS₂ := hS.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg S))
  linarith only [hq,hi,hd,hS₂,mul_le_mul_of_nonneg_right hlen (hp.running_nonneg 0 0),
    mul_le_mul_of_nonneg_right hα'' (sq_nonneg S),mul_pos hg (pow_pos h₀ 2)]

theorem Model.bounded_states (hp : Model P) (R E : ℝ) :
    ∃ S : ℝ, 1 ≤ S ∧ ‖target hp‖ ≤ S ∧
      ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g}, ‖x‖ ≤ R → Heat P T x u y →
        cost P T u y - value P T x ≤ E → StateBound y T S := by
  have hg := gap_pos hp.geometry
  have hk := hp.factor_pos
  let α := min (1/2) (gap g/4 / (24*replayFactor P))
  have hα : 0 < α := by unfold α; positivity
  have hα'' : 24*replayFactor P*α ≤ gap g/4 :=
    (le_div_iff₀' (by positivity : 0 < 24*replayFactor P)).mp (min_le_right _ _)
  let L := (gap g + 2 + 24*replayFactor P) / (gap g ^ 2 * α^2)
  have hl : 0 < L := by unfold L; positivity
  have hL : gap g + 2 + 24*replayFactor P ≤ gap g ^ 2 * L * α^2 := by
    rw [mul_right_comm]
    exact le_of_eq (mul_div_cancel₀ _ (by positivity : gap g ^ 2 * α^2 ≠ 0)).symm
  let B := E + 2*L*running P 0 0
  let c := min 1 (gap g/8)
  have hc : 0 < c := by unfold c; positivity
  let C := max (max 1 ‖target hp‖) (max (R/α) (Real.sqrt (B/c)))
  have h1 : 1 ≤ C := le_max_of_le_left (le_max_left _ _)
  have hZ : ‖target hp‖ ≤ C := le_max_of_le_left (le_max_right _ _)
  refine ⟨C,h1,hZ,fun {T x u y} hx hy he => ?_⟩
  obtain ⟨t,ht,hs⟩ := hy.max_state
  suffices ‖y t‖ ≤ C from hs.mono this
  by_contra! h
  have hm : R/α ≤ ‖y t‖ := le_trans (le_max_of_le_right (le_max_left _ _)) h.le
  have hm' : Real.sqrt (B/c) ≤ ‖y t‖ :=
    le_trans (le_max_of_le_right (le_max_right _ _)) h.le
  have hS : B ≤ c*‖y t‖^2 := (div_le_iff₀' hc).mp (Real.sqrt_le_iff.mp hm').2
  exact hy.peak_impossible hp hs (hZ.trans h.le) he hα.le (min_le_left _ _) hα'' hL hl
    (hx.trans ((div_le_iff₀' hα).mp hm)) (lt_of_lt_of_le one_pos (h1.trans h.le)) hS ht rfl

end HeatSelection
