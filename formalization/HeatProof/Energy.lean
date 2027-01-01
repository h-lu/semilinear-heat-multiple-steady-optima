module

public import HeatProof.Trace
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Green's formula and a uniform Dirichlet lower bound on the ball

The coordinate multiplier xᵢ gives a Poincaré estimate in every nonempty
dimension. No regularity of the weak solution at the sphere beyond the
specified zero trace is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


theorem Allowed.outer_pos (h : Allowed g) : 0 < g.R := h.2.2.1.trans h.2.2.2

def coord (i : Fin g.n) : Space g → ℝ := EuclideanSpace.proj i

theorem coord_smooth (i : Fin g.n) : ContDiff ℝ ∞ (coord i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem partial_coord (i j : Fin g.n) :
    partialAt i (coord j) = fun _ => if j = i then 1 else 0 := by
  funext x
  rw [partialAt, coord, ContinuousLinearMap.fderiv]
  exact PiLp.single_apply 2 ℝ i (1 : ℝ) j

theorem coord_mul_norm {φ : Space g → ℝ} (hφ : Continuous φ) (i : Fin g.n) :
    ‖field (φ * coord i) (hφ.mul (coord_smooth i).continuous)‖ ≤ g.R * ‖field φ hφ‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [field_ae (hf := hφ.mul (coord_smooth i).continuous), field_ae (hf := hφ),
    dx_ae g] with x hx hy hm
  rw [hx,hy, Pi.mul_apply, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((PiLp.norm_apply_le x i).trans (mem_ball_zero_iff.mp hm).le) (norm_nonneg _)

theorem Test.poincare {φ : Space g → ℝ} (hφ : Test (domain g) φ) (hg : Allowed g) (i : Fin g.n) :
    ‖field φ hφ.1.continuous‖ ≤ 2 * g.R *
      ‖field (partialAt i φ) (smooth_partial hφ.1 i).continuous‖ := by
  let v := field φ hφ.1.continuous
  let a := field (partialAt i φ) (smooth_partial hφ.1 i).continuous
  let b := field (φ * coord i) (hφ.1.continuous.mul (coord_smooth i).continuous)
  have hb : ‖b‖ ≤ g.R * ‖v‖ := coord_mul_norm hφ.1.continuous i
  have h := hφ.integrationByParts (ψ := φ * coord i) (hφ.1.mul (coord_smooth i)) i
  rw [partial_mul hφ.1 (coord_smooth i), partial_coord] at h
  have ha : Integrable (fun x => φ x * φ x) (dx g) :=
    (continuous_mem_dx hφ.1.continuous 2).integrable_mul (continuous_mem_dx hφ.1.continuous 2)
  have hc : Integrable (fun x => partialAt i φ x * ((φ * coord i) x)) (dx g) :=
    (continuous_mem_dx (smooth_partial hφ.1 i).continuous 2).integrable_mul
      (continuous_mem_dx (hφ.1.continuous.mul (coord_smooth i).continuous) 2)
  have he : ⟪v,v⟫_ℝ + ⟪a,b⟫_ℝ = -⟪a,b⟫_ℝ := by
    dsimp only [v,a,b]
    rw [field_inner_field, field_inner_field, ← integral_add ha hc]
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.add_apply, Pi.mul_apply, ite_true]
    ring
  change ‖v‖ ≤ 2 * g.R * ‖a‖
  by_cases h0 : v = 0
  · have hr := hg.outer_pos
    rw [h0,norm_zero]
    positivity
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h0)).mp
  rw [real_inner_self_eq_norm_sq] at he
  have hl := (neg_le_abs _).trans ((abs_real_inner_le_norm a b).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg a)))
  nlinarith only [he,hl]

theorem ZeroTrace.poincare {v : H g} {G : Gradient g} (hv : ZeroTrace v G)
    (hg : Allowed g) (i : Fin g.n) : ‖v‖ ≤ 2 * g.R * ‖G i‖ := by
  obtain ⟨_,φ,hφ,hv,hG⟩ := hv
  have h1 := (field_limit fun k => (hφ k).1.continuous).mpr hv
  have h2 := (field_limit fun k => (smooth_partial (hφ k).1 i).continuous).mpr (hG i)
  exact le_of_tendsto_of_tendsto' h1.norm (tendsto_const_nhds.mul h2.norm)
    fun k => (hφ k).poincare hg i

/-- A positive lower bound for the first Dirichlet eigenvalue when the ball is allowed. -/
def gap (g : Geometry) : ℝ := 1 / (2 * g.R) ^ 2

theorem gap_pos (hg : Allowed g) : 0 < gap g := by
  have := hg.outer_pos
  unfold gap
  positivity

theorem ZeroTrace.gap_bound {v : H g} {G : Gradient g} (h : ZeroTrace v G)
    (hg : Allowed g) : gap g * ‖v‖ ^ 2 ≤ ∑ i, ‖G i‖ ^ 2 := by
  let i : Fin g.n := ⟨0,hg.1⟩
  apply le_trans _ (Finset.single_le_sum (f := fun j => ‖G j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hr := hg.outer_pos
  rw [gap,div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ (by positivity : 0 < (2 * g.R) ^ 2)).mpr
  rw [mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.poincare hg i) _

variable {u v h k : H g}

theorem Dirichlet.zero (g : Geometry) : Dirichlet (0 : H g) 0 :=
  ⟨0,0,ZeroTrace.zero g, fun _ j => WeakD.zero j, by simp⟩

theorem Dirichlet.add (hu : Dirichlet u h) (hv : Dirichlet v k) :
    Dirichlet (u+v) (h+k) := by
  obtain ⟨G,D,hG,hD,rfl⟩ := hu
  obtain ⟨A,B,hA,hB,rfl⟩ := hv
  exact ⟨G+A, D+B, hG.add hA, fun i j => (hD i j).add (hB i j),
    by simp only [Pi.add_apply,Finset.sum_add_distrib]⟩

theorem Dirichlet.sub (hu : Dirichlet u h) (hv : Dirichlet v k) :
    Dirichlet (u-v) (h-k) := by
  obtain ⟨G,D,hG,hD,rfl⟩ := hu
  obtain ⟨A,B,hA,hB,rfl⟩ := hv
  exact ⟨G-A, D-B, hG.sub hA, fun i j => (hD i j).sub (hB i j),
    by simp only [Pi.sub_apply,Finset.sum_sub_distrib]⟩

theorem Dirichlet.smul (hu : Dirichlet u h) (c : ℝ) : Dirichlet (c • u) (c • h) := by
  obtain ⟨G,D,hG,hD,rfl⟩ := hu
  exact ⟨c • G, c • D, hG.smul c, fun i j => (hD i j).smul c,
    by simp only [Pi.smul_apply, Finset.smul_sum]⟩

theorem green {G A : Gradient g} {D : Fin g.n → Gradient g}
    (hg : ZeroTrace v G) (hd : ∀ i j, WeakD j (A i) (D i j)) :
    ⟪v, ∑ i, D i i⟫_ℝ = -∑ i, ⟪G i,A i⟫_ℝ := by
  rw [inner_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hg.integrationByParts (hd i i)

theorem Dirichlet.symm_inner (hu : Dirichlet u h) (hv : Dirichlet v k) :
    ⟪u,k⟫_ℝ = ⟪h,v⟫_ℝ := by
  obtain ⟨G,D,hG,hD,rfl⟩ := hu
  obtain ⟨A,B,hA,hB,rfl⟩ := hv
  rw [green hG hB, real_inner_comm, green hA hD]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => real_inner_comm _ _)

theorem Dirichlet.energy (hu : Dirichlet u h) (hg : Allowed g) :
    gap g * ‖u‖ ^ 2 ≤ -⟪u,h⟫_ℝ := by
  obtain ⟨G,D,hG,hD,rfl⟩ := hu
  rw [green hG hD, neg_neg]
  simp only [real_inner_self_eq_norm_sq]
  exact hG.gap_bound hg

end HeatSelection
