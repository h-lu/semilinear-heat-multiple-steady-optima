module

public import HeatProof.AdjointCompact

/-!
# Equality in the domination inequality along finite controlled trajectories
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R D E M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}

structure Calibrated (P : Problem g) (W : H g → ℝ) (T : ℝ) (x : H g)
    (u : Input g) (y : Path g) : Prop where
  state : Heat P T x u y
  equality : excess P T u y + W (y T) = W x

namespace Calibrated

theorem iff_defect (hy : Heat P T x u y) :
    Calibrated P W T x u y ↔ defect P W u y 0 T = 0 := by
  rw [defect_full,hy.2.2.2.1,sub_eq_zero]
  exact ⟨fun h => h.equality,fun he => ⟨hy,he⟩⟩

theorem defect_zero (h : Calibrated P W T x u y) (hp : Model P) (hl : ValueLimit P W)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : defect P W u y a b = 0 :=
  le_antisymm ((h.state.defect_le hp hl ha hab hb le_rfl).trans_eq
    ((iff_defect h.state).mp h)) (h.state.defect_nonneg hp hl ha hab hb)

theorem restrict (h : Calibrated P W T x u y) (hp : Model P) (hl : ValueLimit P W)
    (ht : 0 ≤ t) (ht' : t ≤ T) : Calibrated P W t x u y :=
  (iff_defect (h.state.restrict hp.geometry ht ht')).mpr
    (h.defect_zero hp hl le_rfl ht ht')

theorem part (h : Calibrated P W T x u y) (hp : Model P) (hl : ValueLimit P W)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    Calibrated P W (b-a) (y a) (offset a u) (offset a y) :=
  (iff_defect (h.state.part hp.geometry ha hab hb)).mpr
    ((defect_part _ _ _ _ _ _).symm.trans (h.defect_zero hp hl ha hab hb))

theorem join (h : Calibrated P W s x u y) (hp : Model P)
    (h' : Calibrated P W t (y s) v z) :
    Calibrated P W (s+t) x (joinAt s u v) (joinAt s y z) := by
  refine ⟨h.state.join h'.state hp,?_⟩
  rw [excess,h.state.join_cost h'.state hp,h.state.join_end h'.state]
  have he := h.equality
  have he' := h'.equality
  unfold excess at he he'
  linarith only [he,he']

theorem rate (h : Calibrated P W T x u y) (hp : Model P) (hl : ValueLimit P W)
    (hs : StateBound y T S) {k : NNReal}
    (hk : LipschitzOnWith k W (Metric.closedBall 0 S)) :
    cost P T u y ≤ (2*zeroRate hp S + 8*(k:ℝ)^2)*T := by
  obtain ⟨z,hz,_⟩ := hp.heat_exists h.state.1 x (u := fun _ => 0) MemLp.zero
  have h₀ := hs 0 (left_mem_Icc.mpr h.state.1)
  rw [h.state.2.2.2.1] at h₀
  have h₁ := hl.domination hp hz
  rw [← h.equality] at h₁
  unfold excess at h₁
  have hz' := hz.nonexpansive ((Steady.zero hp).heat hp.geometry hz.1) hp (right_mem_Icc.mpr hz.1)
  simp only [dist_zero_right] at hz'
  have h₂ := hk.dist_le_mul _ (mem_closedBall_zero_iff.mpr (hz'.trans h₀)) _
    (mem_closedBall_zero_iff.mpr (hs T (right_mem_Icc.mpr hz.1)))
  rw [Real.dist_eq,dist_comm] at h₂
  have h₃ := h.state.short_change hz hp
  simp only [sub_zero] at h₃
  have h₄ := (le_trans (le_abs_self _) h₂).trans (mul_le_mul_of_nonneg_left h₃ k.2)
  linarith only [h₁,h₄,hz.zero_rate hp h₀,h.state.norm_cost hp k]

end Calibrated

theorem ValueLimit.input_bound (hl : ValueLimit P W) (hp : Model P) (hS : 0 ≤ S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      StateBound y T S → Calibrated P W T x u y → ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M := by
  obtain ⟨k,hk⟩ := hl.lipschitz hp hS
  let C := 2*zeroRate hp S + 8*(k:ℝ)^2
  have hβ := hp.beta_pos
  have hC : 0 ≤ C := by unfold C zeroRate; positivity
  refine ⟨Real.sqrt (2*C),by positivity,fun hs h => ?_⟩
  have hd := density_le_of_interval h.state.1 (h.state.running_integrable hp)
    (fun _ => hp.running_nonneg _ _) hC (by
      intro a b ha hab hb
      simpa only [part_cost,action] using
        (h.part hp hl ha hab hb).rate hp hl (hs.part ha hab hb) hk)
  filter_upwards [hd] with r hr using Real.le_sqrt_of_sq_le
    ((div_le_iff₀' two_pos).mp ((hp.running_effort _ _).trans hr))

end HeatSelection
