module

public import HeatProof.HeatExtremum

/-!
Strictly positive normalized first mode of the Dirichlet heat equation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace PrincipalHeat
variable {hg : Allowed g} {x y z : H g} {r t s T k : ℝ} {u v f : Path g}


theorem eigen (hg : Allowed g) :
    ∃ x, Positive x ∧ ‖x‖ = 1 ∧ greenMap hg x = radius hg • x := by
  obtain ⟨x,hp,hx,hr⟩ := top hg
  have hi := radius_pos hg
  have hn : x ≠ 0 := fun h => hi.ne (hr ▸ by simp [h])
  have hy : Positive (greenMap hg x) := (green_ae hg hp hn).mono fun _ h => h.le
  have hs := bound hg hp
  rw [hr] at hs
  have hu := hx.antisymm ((mul_le_mul_iff_right₀ hi).mp (by rwa [mul_one]))
  refine ⟨x,hp,hu,?_⟩
  have hg₂ : greenMap hg (greenMap hg x) = radius hg ^ 2 • x := by
    have hb := pow_le_pow_left₀ (norm_nonneg _) (bound hg hy) 2
    rw [hr] at hb
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    refine le_antisymm ?_ (sq_nonneg _)
    rw [norm_sub_sq_real,real_inner_smul_right,green_self,real_inner_self_eq_norm_sq,hr,
      norm_smul_of_nonneg (sq_nonneg _),hu,mul_one]
    linarith only [hb]
  let y := greenMap hg x - radius hg • x
  have he : greenMap hg y = -(radius hg) • y := by
    unfold y
    rw [map_sub,map_smul,hg₂,sq,mul_smul,neg_smul,smul_sub,neg_sub]
  have hd := (green_graph hg y).energy hg
  rw [inner_sub_right,real_inner_self_eq_norm_sq,he,real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hd
  have hw := (mul_nonneg (gap_pos hg).le (sq_nonneg _)).trans hd
  apply sub_eq_zero.mp
  change y = 0
  by_contra hne
  linarith only [hw,mul_pos hi (sq_pos_of_pos (norm_pos_iff.mpr hne)),
    sq_nonneg ‖(-radius hg) • y‖]

structure Mode (g : Geometry) where
  rate : ℝ
  φ : H g
  unit : ‖φ‖ = 1
  pos : 0 < rate
  c : ℝ
  ground : Picone.Ground φ (rate • ContinuousLinearMap.id ℝ (H g)) c

theorem exists_mode (hg : Allowed g) : Nonempty (Mode g) := by
  obtain ⟨x,hp,hx,hr⟩ := eigen hg
  let k := (radius hg)⁻¹
  have hk := inv_pos.mpr (radius_pos hg)
  have hd : Dirichlet x (x-k • x) := by
    apply (green_iff hg).mp
    rw [map_smul,hr,smul_smul,inv_mul_cancel₀ (radius_pos hg).ne',one_smul]
  have hf : Positive (k • x) := by
    filter_upwards [hp,Lp.coeFn_smul k x] with ξ h he
    rw [he,Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg hk.le h
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  obtain ⟨c,hc,hb⟩ := wall_floor hg hd hf hn
  refine ⟨k,x,hx,hk,c,hc,hb,hn,hd,fun _ => k,?_,Eventually.of_forall fun _ => hk.le⟩
  intro y
  filter_upwards [Lp.coeFn_smul k y] with ξ he using he

end PrincipalHeat
end HeatSelection.Switch
