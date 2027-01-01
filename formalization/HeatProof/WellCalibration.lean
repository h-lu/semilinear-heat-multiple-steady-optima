module

public import HeatProof.StablePeak

/-!
# Calibrated arcs leaving a minimizing steady state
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

variable {η : ℝ}

theorem Calibrated.fixed (hc : Calibrated P W T c u y)
    (hp : Model P) (hl : ValueLimit P W) (hm : rho P = m P)
    (hw : c ∈ wells P) (ha : BoundedBy c R) (hR : 0 ≤ R)
    (ht : 0 ≤ t) (ht' : t < T) : y t = c := by
  obtain ⟨d,hd⟩ := mem_wells_iff.mp hw
  obtain ⟨hs,he⟩ := (mem_optima_iff hp).mp hd
  have hconst {S : ℝ} (hS : 0 ≤ S) : Calibrated P W S c (fun _ => d) (fun _ => c) := by
    refine ⟨hs.heat hp.geometry hS,?_⟩
    rw [excess,cost_constant P c d hS,he,hm,mul_comm S,sub_self,zero_add]
  have hj := (hconst zero_le_one).join hp hc
  have ht0 := ht.trans ht'.le
  have h₁ := hj.unique_after (hconst (add_nonneg zero_le_one ht0)) hp hl ha hR
    (s := 1/2) (t := 1+t) (by norm_num) (by linarith only [ht])
    (by linarith only [ht']) (ae_mono (dt_mono le_rfl (by norm_num : (1:ℝ)/2 ≤ 1))
      join_left_ae)
  have h₂ := join_right (v := fun _ => c) (a := 1) hc.state.2.2.2.1.symm ht0
    (show t ∈ Icc 0 T from ⟨ht,ht'.le⟩)
  exact h₂.symm.trans h₁

theorem ValueLimit.near_fixed (hl : ValueLimit P W) (hp : Model P) (hm : rho P = m P)
    (hw : c ∈ wells P) (ha : BoundedBy c R) (hR : 0 ≤ R)
    (ht : 0 ≤ t) (hη : 0 < η) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧
      ∀ ⦃T : ℝ⦄ ⦃x : H g⦄ ⦃u : Input g⦄ ⦃y : Path g⦄,
        L ≤ T → dist x c ≤ δ → Optimal P T x u y →
          ∀ r ∈ Icc 0 t, dist (y r) c < η := by
  by_contra! hbad
  let S := t+1
  have hS : 0 ≤ S := add_nonneg ht zero_le_one
  choose L hL hd using fun n => hl.small_defect hp (‖c‖+1) (Interpolation.mesh_pos n)
  choose H X V Y hH hX ho r hr he using fun n =>
    hbad (Interpolation.mesh n) (S+L n) (Interpolation.mesh_pos n) (add_nonneg hS (hL n))
  have hs (n) : S ≤ H n := (le_add_of_nonneg_right (hL n)).trans (hH n)
  have hx (n) : ‖X n‖ ≤ ‖c‖+1 := by
    have h₁ : Interpolation.mesh n ≤ 1 := div_le_self zero_le_one (by simp)
    have h₂ := (hX n).trans h₁
    rw [dist_eq_norm] at h₂
    exact (norm_le_insert' (X n) c).trans (add_le_add_right h₂ _)
  have hlim : Tendsto X atTop (𝓝 c) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) hX Interpolation.mesh_tendsto)
  obtain ⟨C,_,hc⟩ := hp.action_rate (‖c‖+1)
  have hcost (n) := hc (hx n) (ho n) le_rfl hS (hs n)
  obtain ⟨u,y,hc,σ,hσ,hy⟩ := hl.calibrated_subseq (T := S) hp
    (fun n => (ho n).1.restrict hp.geometry hS (hs n)) hlim hcost
    Interpolation.mesh_tendsto (fun n => hd n (hx n) (ho n) le_rfl hS (hH n))
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hy η hη).exists
  have hh := hn (r (σ n)) (Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) (hr _))
  rw [hc.fixed hp hl hm hw ha hR (hr _).1 (lt_of_le_of_lt (hr _).2
    (lt_add_one _)),dist_comm] at hh
  exact (he (σ n)).not_gt hh

end HeatSelection
