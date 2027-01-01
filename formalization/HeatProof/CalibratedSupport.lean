module

public import HeatProof.ReplayTail

/-!
# The limiting adjoint supports the correction at the initial datum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}


theorem ValueLimit.diff_limit (hl : ValueLimit P W) (x c : H g) :
    Tendsto (fun t => value P t c - value P t x) atTop (𝓝 (W c-W x)) := by
  simpa only [reduced,sub_sub_sub_cancel_right] using (hl.point c).sub (hl.point x)

theorem ValueLimit.adjoint_support (hl : ValueLimit P W) (hp : Model P) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∃ A L : ℝ, 0 ≤ A ∧ ∀ {T s : ℝ} {x : H g} {u : Input g} {y : Path g},
      BoundedBy x R → StateBound y T S → Calibrated P W T x u y → 0 < s → s < T →
      ∃ p, LocalAdjoint P s y p ∧ (∀ r ∈ Icc 0 s, BoundedBy (p r) A) ∧
        SupportsAt W R x (p 0) L ∧
        ∀ᵐ r ∂dt 0 s, u r = -cut (du_le_dx hp.geometry) (p r) := by
  obtain ⟨B,hB,hb⟩ := hl.input_bound hp hS
  obtain ⟨C,_,hc⟩ := hp.optimal_input_bound S
  obtain ⟨A,L,δ,ha,hδ,hd⟩ := hp.replays hR (hB.trans (le_max_left B C))
  refine ⟨A,L,ha,?_⟩
  intro T s x u y hx hy h hs hs'
  have hu := hb hy h
  have h₁ := h.state.bounded hp hx.norm_le hx hR hu hB
  have h₂ (n : ℕ) : ∃ p, LocalAdjoint P T y p ∧ (∀ r ∈ Icc 0 T, BoundedBy (p r) A) ∧
      δ * (∫ r, ‖controlGradient hp.geometry u p r‖^2 ∂dt 0 T) ≤
        cost P T u y + value P n (y T) - value P (T+n) x ∧
      ∀ c, BoundedBy c R → value P (T+n) c - value P (T+n) x ≤
        ⟪p 0,c-x⟫_ℝ + L*‖c-x‖^2 + (cost P T u y + value P n (y T) - value P (T+n) x) := by
    obtain ⟨v,z,hz,he⟩ := hp.optimal_exists (Nat.cast_nonneg n) (y T)
    have hv := hc (hy T (right_mem_Icc.mpr h.state.1)) hz
    obtain ⟨p,hp'⟩ := hd hx (h.state.join hz.1 hp) (join_input_le h.state.1 hz.1.1
      (hu.mono fun _ h' => le_max_of_le_left h') (hv.mono fun _ h' => le_max_of_le_right h'))
    exact ⟨p,hp'.prefix h.state hz hδ⟩
  choose Z hZ hA he hE using h₂
  obtain ⟨p,hp',hb',σ,hσ,hu'⟩ := adjoint_subseq (Y := fun _ => y) hp hZ
    (fun _ => h₁) hA (fun _ _ => tendsto_const_nhds) hs hs'
  refine ⟨p,hp',hb',?_,feedback_limit hp.geometry h.state.2.1
    (fun n => (hZ (σ n)).continuous h.state.1) hδ
    ((h.tail_gap hl).comp (tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop))
    (fun n => he (σ n)) hu' (hp'.continuous hs.le) hs'.le⟩
  intro c hc
  have ht : Tendsto (fun n => (σ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
  have ht' := tendsto_atTop_add_const_left _ T ht
  have hi := (hu'.tendsto_at (left_mem_Icc.mpr hs.le)).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := c-x))
  have hj := (hi.add_const (L*‖c-x‖^2)).add ((h.tail_gap hl).comp ht)
  rw [add_zero] at hj
  exact le_of_tendsto_of_tendsto ((hl.diff_limit x c).comp ht') hj
    (Eventually.of_forall fun n => hE (σ n) c hc)

end HeatSelection
