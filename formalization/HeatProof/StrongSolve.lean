module

public import HeatProof.Velocity

/-!
# Full regularity for zero initial data and positive-time optimal suffixes
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {R M : ℝ}

theorem Model.zero_solve (hp : Model P) (hT : 0 ≤ T) (hw : MemLp W 2 (dt 0 T)) :
    ∃ y v, y 0 = 0 ∧ StrongEquation P 0 T y W v ∧
      (∫ r, ‖v r‖^2 ∂dt 0 T) ≤ ∫ r, ‖W r‖^2 ∂dt 0 T := by
  choose Y hY using fun n => regular_exists hp (Interpolation.mesh_pos n) hT 0 hw
  let M := ∫ r, ‖W r‖^2 ∂dt 0 T
  obtain ⟨y,hy,σ,hσ,hl⟩ := regular_compact hY Interpolation.mesh_le
    Interpolation.mesh_tendsto (M := M) (fun _ => le_rfl)
  have h₀ : y 0 = 0 := tendsto_nhds_unique (hl.tendsto_at (left_mem_Icc.mpr hT))
    (tendsto_const_nhds.congr fun n => (hY (σ n)).initial.symm)
  obtain ⟨v,hv,hm⟩ := velocity_limit (he := fun n => Interpolation.mesh_pos (σ n))
    (M := M) (fun _ => hY _) (Interpolation.mesh_tendsto.comp hσ.tendsto_atTop)
    le_rfl hT hy hl (fun n => by
      have h := (hY (σ n)).dissipation (M := M) le_rfl le_rfl hT le_rfl
      rw [(hY _).initial,envelope_zero] at h
      linarith only [h,envelope_nonneg hp (Interpolation.mesh_pos (σ n)) (Y (σ n) T)])
  exact ⟨y,v,h₀,hv,hm⟩

theorem Heat.positive_velocity (hy : Heat P T x u y) (hp : Model P)
    (hs : 0 < s) (ht : s ≤ T) (hM : (∫ r, ‖force hp.geometry u r‖^2 ∂dt 0 T) ≤ M) :
    ∃ v, StrongEquation P s T y (force hp.geometry u) v ∧
      (∫ r, ‖v r‖^2 ∂dt s T) ≤ 2*smoothBound g x M s + M := by
  obtain ⟨σ,Y,hσ,hY,hl⟩ := hy.regular_tendsto hp
  exact velocity_limit hY (Interpolation.mesh_tendsto.comp hσ.tendsto_atTop) hs.le ht
    hy.2.2.1 hl (fun k => (hY k).rate_le (Interpolation.mesh_le _) hM hs ht)

theorem Model.tail_velocity (hp : Model P) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      1 ≤ T → ‖x‖ ≤ R → Optimal P (1+T) x u y →
      ∃ v, StrongEquation P 0 T (offset 1 y) (force hp.geometry (offset 1 u)) v ∧
        (∫ r, ‖v r‖^2 ∂dt 0 T) ≤ M*T := by
  obtain ⟨C,hC,h⟩ := hp.action_rate R
  have hg := strength_pos hp.geometry
  refine ⟨2*(R^2 + 4*C/strength g + 2*C)+4*C,by positivity,?_⟩
  intro T x u y ht hx hy
  have hm : cost P (1+T) u y ≤ 2*C*T := by
    have h' : cost P (1+T) u y ≤ C*(1+T-0) := h hx hy le_rfl hy.1.1 le_rfl
    linarith only [h',mul_le_mul_of_nonneg_left ht hC]
  obtain ⟨v,hv,hv'⟩ := hy.1.positive_velocity hp one_pos
    (le_add_of_nonneg_right (zero_le_one.trans ht)) (hy.1.work_le hp hm)
  refine ⟨offset 1 v,StrongEquation.translate (a := 1) (s := 0) (T := T) (W := force hp.geometry u) (by rwa [add_zero]),?_⟩
  rw [show (∫ r, ‖offset 1 v r‖^2 ∂dt 0 T) = _ from
    offset_integral (fun r => ‖v r‖^2) 1 0 T,add_zero]
  apply hv'.trans
  unfold smoothBound
  rw [div_one]
  rw [← mul_assoc 2 (2*C) T, show 2 * (2 * C) = 4*C by ring, mul_div_right_comm (4*C) T (strength g)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2,le_mul_of_one_le_right (sq_nonneg R) ht]

end HeatSelection
