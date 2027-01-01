module

public import HeatProof.LoopVariation

/-!
# The first variation on a periodic Dirichlet trajectory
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

theorem Derivatives.scale (hy : Derivatives s T y p h) (ε : ℝ) :
    Derivatives s T (ε • y) (ε • p) (ε • h) := by
  refine ⟨hy.1.const_smul _,hy.2.1.const_smul _,fun t ht => ?_,?_⟩
  · simp only [Pi.smul_apply,integral_smul,hy.2.2.1 t ht,smul_add]
  filter_upwards [hy.2.2.2] with t ht using ht.smul _

def LinearLoop (hg : Allowed g) (D : Linearized P a b) (T : ℝ) (V : Input g) (w : Path g) :=
  w T = w 0 ∧ ∃ q l : Path g, Derivatives 0 T w q l ∧
    ∀ᵐ r ∂dt 0 T, q r-l r+D.Q (w r) = inject hg (V r)

theorem linear_period_bound (hp : Model P) (D : Linearized P a b)
    (hT : 0 < T) (hM : 0 ≤ M) (hy : Derivatives 0 T y q h)
    (he : y T = y 0)
    (hf : ∀ᵐ r ∂dt 0 T, ‖q r-h r+D.Q (y r)‖ ≤ M) :
    StateBound y T (M/gap g) := by
  refine stable_loop hT hM hp.geometry he ?_
  intro t ht
  have hi := dt_mono (le_refl 0) ht.2
  have hg := gap_pos hp.geometry
  have hh (r) (hr : Dirichlet (y r) (h r)) (hf' : ‖q r-h r+D.Q (y r)‖ ≤ M) :
      gap g * ‖y r‖^2 + 2*⟪y r,q r⟫_ℝ ≤ M^2/gap g := by
    apply young_sq _ _ _ _ hg
    have hu := (real_inner_le_norm (y r) _).trans (mul_le_mul_of_nonneg_left hf' (norm_nonneg _))
    rw [inner_add_right,inner_sub_right] at hu
    linarith only [hu,hr.energy hp.geometry,D.positive hp (y r)]
  have h₁ := (hy.primitive.restrict le_rfl ht.2).weighted_bound (k := gap g) ht.1
    (integrable_const (M^2/gap g)) (ae_mono hi ((hy.2.2.2.and hf).mono
      fun r hr => hh r hr.1 hr.2))
  simpa only [mul_zero,Real.exp_zero,one_mul] using h₁

def affineInput (u : U g) (V : Input g) (ε : ℝ) : Input g := fun t => u + ε • V t

theorem affineInput_bound (u : U g) (hV : ∀ t, ‖V t‖ ≤ M) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (∀ t, ‖affineInput u V ε t-u‖ ≤ M*ε) ∧ (∀ t, ‖affineInput u V ε t‖ ≤ ‖u‖+M) := by
  have hn (t) : ‖ε • V t‖ ≤ M*ε := by
    rw [norm_smul,Real.norm_of_nonneg hε,mul_comm]
    exact mul_le_mul_of_nonneg_right (hV t) hε
  exact ⟨fun t => by rw [affineInput,add_sub_cancel_left];exact hn t,
    fun t => (norm_add_le _ _).trans (add_le_add_right ((hn t).trans
      (mul_le_of_le_one_right ((norm_nonneg _).trans (hV t)) hε')) _)⟩

theorem Steady.loop_bounds (ha : Steady P a u) (hp : Model P) (hM : 0 ≤ M) :
    ∃ R K : ℝ, 0 ≤ K ∧ BoundedBy a R ∧ ∀ ⦃T ε : ℝ⦄ ⦃V : Input g⦄ ⦃y : Path g⦄,
      1 ≤ T → (∀ t, ‖V t‖ ≤ M) → 0 ≤ ε → ε ≤ 1 →
      Loop P T (affineInput u V ε) y →
      ∀ t ∈ Icc 0 T, BoundedBy (y t) R ∧ BoundedBy (y t-a) (K*ε) := by
  have h₀ := add_nonneg (norm_nonneg u) hM
  obtain ⟨K,hK,hh⟩ := hp.loop_sup h₀
  refine ⟨_,K*M,mul_nonneg hK hM,ha.bound hp (le_add_of_nonneg_right hM),?_⟩
  intro T ε V y ht hV hε hε' hy t hr
  obtain ⟨h₁,h₂⟩ := affineInput_bound u hV hε hε'
  rw [mul_assoc]
  exact ⟨hy.bound hp ht (Eventually.of_forall h₂) h₀ hr,
    hh ht hy (ha.loop hp.geometry hy.1) (Eventually.of_forall h₂)
      (Eventually.of_forall fun _ => le_add_of_nonneg_right hM)
      (mul_nonneg hM hε) (Eventually.of_forall h₁) _ hr⟩

end HeatSelection
