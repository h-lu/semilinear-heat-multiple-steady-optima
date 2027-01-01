module

public import HeatProof.Waves

/-!
# A nonpositive harmonic direction yields a periodic trajectory of small defect
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}
variable {ν σ : ℝ} {i k z w : H g}
variable {D : Linearized P a p} {hg : Allowed g} {hp : Model P}
variable {T ε C : ℝ}

theorem wave_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →L[ℝ] E) (x y : E) (ν t : ℝ) :
    ⟪wave ν x y t,L (wave ν x y t)⟫_ℝ + ⟪wave ν y (-x) t,L (wave ν y (-x) t)⟫_ℝ =
      ⟪x,L x⟫_ℝ + ⟪y,L y⟫_ℝ := by
  simp only [wave,smul_neg,sub_neg_eq_add,map_sub,map_add,map_smul,inner_sub_left,
    inner_add_left,inner_sub_right,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  linear_combination (⟪x,L x⟫_ℝ + ⟪y,L y⟫_ℝ) * Real.cos_sq_add_sin_sq (ν*t)

theorem wave_quadratic (D : Linearized P a p) (u v : U g) (x y : H g)
    (ν : ℝ) (ht : 0 ≤ T) :
    (∫ r, quadraticPath D (wave ν u v) (wave ν x y) r ∂dt 0 T) +
    (∫ r, quadraticPath D (wave ν v (-u)) (wave ν y (-x)) r ∂dt 0 T) =
      T * harmonicCost D u v x y := by
  have h₁ := wave_inner (ContinuousLinearMap.id ℝ (U g)) u v ν
  simp only [ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq] at h₁
  rw [← integral_add (dt_cont_int (quadratic_cont D (wave_cont _ _ _)
    (wave_cont _ _ _)).continuousOn) (dt_cont_int (quadratic_cont D
      (wave_cont _ _ _) (wave_cont _ _ _)).continuousOn)]
  rw [show T*harmonicCost D u v x y = ∫ _ : ℝ, harmonicCost D u v x y ∂dt 0 T by
    rw [integral_const,dt_univ ht,sub_zero,smul_eq_mul]]
  apply integral_congr_ae
  filter_upwards with t
  rw [quadraticPath,quadraticPath,add_add_add_comm,h₁,wave_inner,harmonicCost]

theorem affine_mem {V : Input g} (h : Continuous V) (u : U g) (ε T : ℝ) :
    MemLp (affineInput u V ε) 2 (dt 0 T) :=
  dt_memLp ((continuous_const (y := u)).add ((continuous_const (y := ε)).smul h)).continuousOn 2

theorem Triple.two_phases {c : U g} (ht : Triple P a c p) (hp : Model P)
    (h : Harmonic D ν (inject hp.geometry u) (inject hp.geometry v) x y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃T ε : ℝ⦄ ⦃Y Z : Path g⦄,
      1 ≤ T → WavePeriod ν T → 0 ≤ ε → ε ≤ 1 →
      Loop P T (affineInput c (wave ν u v) ε) Y →
      Loop P T (affineInput c (wave ν v (-u)) ε) Z →
      2*(cost P T (affineInput c (wave ν u v) ε) Y - m P*T) +
        2*(cost P T (affineInput c (wave ν v (-u)) ε) Z - m P*T) ≤
          T*(ε^2 * harmonicCost D u v x y + 2*C*ε^3) := by
  obtain ⟨C,hC,hc⟩ := ht.loop_upper hp D (add_nonneg (norm_nonneg u) (norm_nonneg v))
  refine ⟨C,hC,?_⟩
  intro T ε Y Z hT hw hε hε' hY hZ
  have hT' := zero_le_one.trans hT
  have h₁ := hc hT (wave_cont _ _ _) (wave_cont _ _ _) (wave_bound ν u v)
    (h.wave_loop hw hT') hε hε' hY
  have h₂ := hc hT (wave_cont _ _ _) (wave_cont _ _ _)
    (fun t => by simpa only [norm_neg,add_comm ‖v‖] using wave_bound ν v (-u) t)
    (h.rotate.wave_loop hw hT') hε hε' hZ
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [add_add_add_comm,← mul_add,wave_quadratic D u v x y ν hT']
  ring

theorem Triple.wave_defect {c : U g} (ht : Triple P a c p) (hp : Model P)
    (h : Harmonic D ν (inject hp.geometry u) (inject hp.geometry v) x y)
    (hm : rho P = m P) (hd : harmonicCost D u v x y ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃T ε : ℝ⦄ ⦃Y : Path g⦄,
      1 ≤ T → WavePeriod ν T → 0 ≤ ε → ε ≤ 1 →
      Loop P T (affineInput c (wave ν u v) ε) Y →
      excess P T (affineInput c (wave ν u v) ε) Y ≤ T*C*ε^3 := by
  obtain ⟨C,hC,hc⟩ := ht.two_phases hp h
  refine ⟨C,hC,?_⟩
  intro T ε Y hT hw hε hε' hY
  obtain ⟨Z,hZ,_⟩ := hp.loop_exists hY.1 (affine_mem (wave_cont ν v (-u)) c ε T)
  rw [excess,hm]
  have h₁ := hp.rho_eq_iff.mp hm _ _ _ hZ
  linarith only [h₁,hc hT hw hε hε' hY hZ,mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hY.1.le (sq_nonneg ε)) hd]

end HeatSelection
