module

public import HeatProof.Replay

/-!
# Removing a block of input and replaying the actual suffix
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

def replayFactor (P : Problem g) : ℝ := P.β / gap g

theorem Model.factor_pos (hp : Model P) : 0 < replayFactor P :=
  div_pos hp.beta_pos (gap_pos hp.geometry)

theorem Heat.zero_cost (hy : Heat P T x (fun _ => 0) y) (hp : Model P) :
    cost P T (fun _ => 0) y ≤ T * running P 0 0 +
      replayFactor P * (‖target hp‖ + ‖x‖) * ‖x‖ := by
  have h := ((Steady.zero hp).heat hp.geometry hy.1).replay hy hp (S := 0) (D := ‖x‖)
    (fun _ _ => (norm_zero).le) (dist_zero_left _).le
  rw [cost_constant _ _ _ hy.1,dist_zero_left,zero_add,abs_sub_comm] at h
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)

theorem Heat.erase (hy : Heat P T x u y) (hp : Model P) (hs : StateBound y T S)
    (he : cost P T u y - value P T x ≤ E) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hw : Heat P (b-a) (y a) (fun _ => 0) z) :
    action P u y a b ≤ E + cost P (b-a) (fun _ => 0) z +
      replayFactor P * (S+‖target hp‖+2*S) *
        (if b = T then 0 else ‖y a‖ + ‖y b‖) := by
  have hP := (hy.restrict hp.geometry ha (hab.trans hb)).join hw hp
  have hV := hP.join_value hp (sub_nonneg.mpr hb)
  rw [(hy.restrict hp.geometry ha (hab.trans hb)).join_cost hw hp,
    (hy.restrict hp.geometry ha (hab.trans hb)).join_end hw,add_sub_cancel,add_sub_cancel] at hV
  have hcut : value P (T-b) (z (b-a)) ≤ action P u y b T +
      replayFactor P * (S+‖target hp‖+2*S) *
        (if b = T then 0 else ‖y a‖ + ‖y b‖) := by
    split
    · subst b
      simp [action,dt_same,value_zero_time]
    have hz := hy.part hp.geometry (ha.trans hab) hb le_rfl
    obtain ⟨w,hw',_⟩ := hp.heat_exists hz.1 (z (b-a)) hz.2.1
    have hdec : ‖z (b-a)‖ ≤ ‖y a‖ := by
      simpa only [dist_zero_right] using hw.nonexpansive
        ((Steady.zero hp).heat hp.geometry hw.1) hp (right_mem_Icc.mpr hw.1)
    have hd : dist (y b) (z (b-a)) ≤ ‖y a‖ + ‖y b‖ := by
      exact (dist_le_norm_add_norm _ _).trans (by linarith only [hdec])
    have hd' := hd.trans (show ‖y a‖ + ‖y b‖ ≤ 2*S from by
      linarith only [hs _ ⟨ha,hab.trans hb⟩,hs _ ⟨ha.trans hab,hb⟩])
    have hdiff := hz.replay hw' hp (hs.part (ha.trans hab) hb le_rfl) hd'
    rw [part_cost,abs_sub_comm] at hdiff
    apply (hw'.value_le hp).trans
    apply sub_le_iff_le_add'.mp
    apply (le_trans (le_abs_self _) hdiff).trans
    have hS := hs.nonneg hy.1
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg hp.factor_pos.le (by positivity))
  have hi : cost P a u y + action P u y a b = cost P b u y :=
    hy.action_add hp le_rfl ha hab hb
  have hj : cost P b u y + action P u y b T = cost P T u y :=
    hy.action_add hp le_rfl (ha.trans hab) hb le_rfl
  linarith only [he,hV,hcut,hi,hj]

theorem Heat.delete (hy : Heat P T x u y) (hp : Model P) (hs : StateBound y T S)
    (hs' : ‖target hp‖ ≤ S)
    (he : cost P T u y - value P T x ≤ E) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hma : ‖y a‖ ≤ M) (hmb : b = T ∨ ‖y b‖ ≤ M) :
    action P u y a b ≤ E + (b-a)*running P 0 0 + 12*replayFactor P*S*M := by
  obtain ⟨z,hz,_⟩ := hp.heat_exists (sub_nonneg.mpr hab) (y a) (u := fun _ => 0) MemLp.zero
  have hw := hz.zero_cost hp
  have hd := hy.erase hp hs he ha hab hb hz
  have hm := (norm_nonneg _).trans hma
  have hs₀ := hs.nonneg hy.1
  have hk := hp.factor_pos.le
  have hB : (if b = T then 0 else ‖y a‖ + ‖y b‖) ≤ 2*M := by
    split
    · positivity
    · next h => linarith only [hma,hmb.resolve_left h]
  have hl : replayFactor P * (‖target hp‖ + ‖y a‖) * ‖y a‖ ≤ replayFactor P * (4*S) * M :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by
      linarith only [hs',hs _ ⟨ha,hab.trans hb⟩,hs₀]) hk) hma (norm_nonneg _) (by positivity)
  have hr := mul_le_mul_of_nonneg_left hB
    (show 0 ≤ replayFactor P * (S+‖target hp‖+2*S) by positivity)
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show S+‖target hp‖+2*S ≤ 4*S by linarith only [hs']) hk)
    (show 0 ≤ 2*M by positivity)
  linarith only [hl,hr,hc,hw,hd]

end HeatSelection
