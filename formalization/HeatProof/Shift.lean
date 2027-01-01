module

public import HeatProof.Rellich
public import HeatProof.Contraction
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# The shifted resolvent

Lax–Milgram is applied on the state Hilbert space to I + c(-Δ)⁻¹.
The inverse then supplies a solution with every required weak derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {f h a b : H g} {c : ℝ}

theorem shift_solve (hg : Allowed g) (hc : 0 ≤ c) (f : H g) :
    ∃ a, Dirichlet a (c • a - f) := by
  let T := ContinuousLinearMap.id ℝ (H g) + c • poisson hg
  let B : H g →L[ℝ] H g →L[ℝ] ℝ := (innerSL ℝ).comp T
  have h : IsCoercive B := by
    refine ⟨1,zero_lt_one,fun u => ?_⟩
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u + c • poisson hg u,u⟫_ℝ
    rw [one_mul,← sq,inner_add_left,real_inner_self_eq_norm_sq,real_inner_smul_left]
    exact le_add_of_nonneg_right (mul_nonneg hc (poisson_nonneg hg u))
  obtain ⟨z,hz⟩ := h.continuousLinearEquivOfBilin.surjective f
  have he : z + c • poisson hg z = f := by
    apply ext_inner_right ℝ
    intro w
    exact (h.continuousLinearEquivOfBilin_apply z w).symm.trans (by rw [hz])
  refine ⟨poisson hg z,?_⟩
  rw [← he,sub_add_cancel_right]
  exact poisson_spec hg z

theorem Dirichlet.shift_bound (hu : Dirichlet a (c • a - f)) (hg : Allowed g) :
    (gap g + c) * ‖a‖ ≤ ‖f‖ := by
  rcases (norm_nonneg a).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact norm_nonneg _
  apply (mul_le_mul_iff_left₀ h).mp
  have he := hu.energy hg
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at he
  linarith only [he,(le_abs_self _).trans (abs_real_inner_le_norm a f)]

theorem Dirichlet.shift_difference (hu : Dirichlet a (c • a - f))
    (hv : Dirichlet b (c • b - h)) (hg : Allowed g) :
    (gap g + c) * ‖a-b‖ ≤ ‖f-h‖ := by
  have hd := hu.sub hv
  rw [sub_sub_sub_comm,← smul_sub] at hd
  exact hd.shift_bound hg

theorem lipschitz_defect {ψ : ℝ → ℝ} {K : NNReal}
    (hψ : Monotone ψ) (hl : LipschitzWith K ψ) :
    LipschitzWith K (fun x => K * x - ψ x) := by
  have he {x y : ℝ} (h : y ≤ x) :
      0 ≤ (K:ℝ)*x - ψ x - (K*y - ψ y) ∧
      (K:ℝ)*x - ψ x - (K*y - ψ y) ≤ K * (x-y) := by
    have hh := hl.dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hψ h)),
      abs_of_nonneg (sub_nonneg.mpr h)] at hh
    constructor <;> linarith only [hh,hψ h]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases le_total y x with h|h
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (he h).1,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (he h).2
  · rw [dist_comm,dist_comm x y,Real.dist_eq,Real.dist_eq,abs_of_nonneg (he h).1,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (he h).2

theorem lip_solve (hg : Allowed g) (hc : 0 ≤ c) (f : H g) {ψ : ℝ → ℝ} {K : NNReal}
    (hψ : Monotone ψ) (hz : ψ 0 = 0) (hl : LipschitzWith K ψ) :
    ∃ a, Dirichlet a (c • a + hl.compLp hz a - f) := by
  let d := c + (K:ℝ)
  have hd : 0 ≤ d := add_nonneg hc K.coe_nonneg
  have hpos := add_pos_of_pos_of_nonneg (gap_pos hg) hd
  have he := lipschitz_defect hψ hl
  have h0 : (K:ℝ) * (0:ℝ) - ψ 0 = 0 := by simp [hz]
  let Q : H g → H g := he.compLp h0
  choose T hT using fun a : H g => shift_solve hg hd (f + Q a)
  let k : NNReal := ⟨K / (gap g + d),div_nonneg K.coe_nonneg hpos.le⟩
  have ht : ContractingWith k T := by
    constructor
    · change (K:ℝ) / (gap g + d) < 1
      rw [div_lt_one hpos]
      unfold d
      linarith only [hc,gap_pos hg]
    · apply LipschitzWith.of_dist_le_mul
      intro a b
      rw [dist_eq_norm,dist_eq_norm]
      change ‖T a - T b‖ ≤ (K:ℝ) / (gap g + d) * ‖a-b‖
      rw [div_mul_eq_mul_div,le_div_iff₀ hpos,mul_comm]
      have hh := (hT a).shift_difference (hT b) hg
      rw [add_sub_add_left_eq_sub] at hh
      exact hh.trans (he.norm_compLp_sub_le h0 a b)
  let a := ht.fixedPoint T
  have ha : T a = a := ht.fixedPoint_isFixedPt
  have hq : Q a = (K:ℝ) • a - hl.compLp hz a := by
    apply Lp.ext
    apply (he.coeFn_compLp h0 a).trans
    refine EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm
    filter_upwards [Lp.coeFn_smul (K:ℝ) a,hl.coeFn_compLp hz a] with x hx hy
    simp only [Pi.sub_apply,hx,hy,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  have hu := hT a
  rw [ha,hq,show d = c + (K:ℝ) from rfl,add_smul] at hu
  refine ⟨a,?_⟩
  convert hu using 1
  abel

end HeatSelection
