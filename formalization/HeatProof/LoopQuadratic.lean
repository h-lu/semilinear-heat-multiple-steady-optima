module

public import HeatProof.CostExpansion

/-!
# From the periodic graph to an upper bound by the linearized quadratic integral
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T R M C B J K L ε δ ν : ℝ}
    {u v : U g} {V : Input g} {y z w p q h l F : Path g}
    {D : Linearized P a b} {hp : Model P}

def quadraticPath (D : Linearized P a b) (V : Input g) (w : Path g) (r : ℝ) :=
  ‖V r‖^2 + ⟪w r,D.M (w r)⟫_ℝ

theorem quadratic_cont (D : Linearized P a b) (hv : Continuous V) (hw : Continuous w) :
    Continuous (quadraticPath D V w) :=
  (hv.norm.pow 2).add (hw.inner (D.M.continuous.comp hw))

theorem periodic_increment (hp : Model P) (hy : Loop P T V y) (hd : Derivatives 0 T y q h)
    (b : H g) {Q : ℝ → ℝ} (hc : Continuous Q)
    (he : ∀ᵐ r ∂dt 0 T, 2 * (running P (y r) (V r) - m P + ⟪b,q r⟫_ℝ) ≤
      ε^2 * Q r + C*ε^3) :
    2*(cost P T V y - m P*T) ≤ ε^2 * (∫ r, Q r ∂dt 0 T) + T*(C*ε^3) := by
  have h₁ := hy.2.1.running_integrable hp
  have h₂ := integrable_const (μ := dt 0 T) (m P)
  have h₃ := dt_inner_integrable (f := fun _ => b) (memLp_const b) hd.1
  have h₄ := dt_cont_int (hc.continuousOn (s := Icc 0 T))
  have hi := integral_mono_ae (((h₁.sub h₂).add h₃).const_mul 2)
    ((h₄.const_mul (ε^2)).add (integrable_const (C*ε^3))) he
  have hq : (∫ r, q r ∂dt 0 T) = 0 :=
    (add_left_cancel ((hd.2.2.1 T (right_mem_Icc.mpr hy.1.le)).symm.trans
      (hy.2.2.trans (add_zero _).symm)))
  rw [integral_const_mul,integral_add' (h₁.sub h₂) h₃,integral_sub' h₁ h₂,
    integral_add' (h₄.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,integral_const,dt_univ hy.1.le,sub_zero,smul_eq_mul,smul_eq_mul] at hi
  rw [integral_inner (hd.1.integrable (by norm_num)),hq,inner_zero_right,add_zero,mul_comm T (m P)]
    at hi
  exact hi

theorem Triple.loop_upper (ht : Triple P a u b) (hp : Model P) (D : Linearized P a b)
    (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃T ε : ℝ⦄ ⦃V : Input g⦄ ⦃w y : Path g⦄,
      1 ≤ T → Continuous V → Continuous w → (∀ t, ‖V t‖ ≤ M) →
      LinearLoop hp.geometry D T V w → 0 ≤ ε → ε ≤ 1 → Loop P T (affineInput u V ε) y →
      2*(cost P T (affineInput u V ε) y - m P*T) ≤
        ε^2*(∫ r, quadraticPath D V w r ∂dt 0 T) + T*(C*ε^3) := by
  obtain ⟨R,K,hK,ha,hb⟩ := ht.1.1.loop_bounds hp hM
  obtain ⟨B,hB,hb'⟩ := ht.2.1.bounded hp
  obtain ⟨C,hC,hc⟩ := hp.third_bound R
  obtain ⟨L,hL,hl⟩ := hp.taylor_bound R
  obtain ⟨z,A,hz,hA,h₀⟩ := (steady_iff_drift hp.geometry).mp ht.1.1
  let N := K*‖ones g‖
  let E := L*K^2*‖ones g‖/gap g
  have hN : 0 ≤ N := by unfold N;positivity
  have hE : 0 ≤ E := by have hg := gap_pos hp.geometry;unfold E;positivity
  refine ⟨B*C*K*N^2 + ‖D.M‖*(2*N+E)*E,by positivity,?_⟩
  intro T ε V w y hT hV hw hm he hε hε' hy
  obtain ⟨q,h,F,hd,_,hf⟩ := hy.balance hp
  have hi := hb hT hm hε hε' hy
  have hj := ht.1.1.loop_error hp he hy ha hi hl hL
  apply periodic_increment hp hy hd b (quadratic_cont D hV hw)
  filter_upwards [hf,hd.2.2.2,dt_ae_closed 0 T] with r hr hx hr'
  obtain ⟨hy',hd'⟩ := hi r hr'
  have hn : ‖y r-a‖ ≤ N*ε := hd'.norm_le.trans_eq (by unfold N;ring)
  have h₁ := (abs_le.mp (hc.pair D ha hy' hb' hd' hC hA hr.1)).2
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    (by positivity : 0 ≤ B*C*(K*ε))
  have h₃ := weight_expansion D.M hε hε' hN hE hn (hj r hr')
  rw [ht.increment hp D hz h₀ hx hr.2,affineInput,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg hε,quadraticPath]
  linarith only [h₁,h₂,h₃]

end HeatSelection
