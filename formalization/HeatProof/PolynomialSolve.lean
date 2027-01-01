module

public import HeatProof.Degree

/-!
# Exact solution on polynomial data

The rank calculation takes place after restriction to the ball. It needs
no identification of a global function from a chosen representative in L².
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {a b F : H g} {φ ψ : Space g → ℝ}

theorem Dirichlet.gap_norm (hu : Dirichlet a F) (hg : Allowed g) :
    gap g * ‖a‖ ≤ ‖F‖ := by
  rcases (norm_nonneg a).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact norm_nonneg _
  apply (mul_le_mul_iff_left₀ h).mp
  rw [mul_assoc,← sq,mul_comm ‖F‖]
  exact (hu.energy hg).trans ((neg_le_abs _).trans (abs_real_inner_le_norm _ _))

theorem Dirichlet.injective (ha : Dirichlet a F) (hb : Dirichlet b F) (hg : Allowed g) :
    a = b := by
  have he := (ha.sub hb).gap_norm hg
  rw [sub_self,norm_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right he (gap_pos hg)))

theorem lap_add (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    lap (φ+ψ) = lap φ + lap ψ := by
  unfold lap
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [partial_add hφ hψ,partial_add (smooth_partial hφ i) (smooth_partial hψ i)]

theorem lap_smul (hφ : ContDiff ℝ ∞ φ) (c : ℝ) :
    lap (c • φ) = c • lap φ := by
  unfold lap
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [partial_smul hφ,partial_smul (smooth_partial hφ i)]

namespace polys

variable {d : ℕ}

def restrict (g : Geometry) (d : ℕ) : polys g d →ₗ[ℝ] H g where
  toFun f := field f.val (smooth f.property).continuous
  map_add' f z := field_add (smooth f.property).continuous (smooth z.property).continuous
  map_smul' c f := field_smul (smooth f.property).continuous c

def poissonMap (g : Geometry) (d : ℕ) : polys g d →ₗ[ℝ] polys g d where
  toFun f := ⟨lap (wall g * f.val),lap_wall_mem f.property⟩
  map_add' := by
    intro f z
    apply Subtype.ext
    change lap (wall g * (f.val + z.val)) = _
    rw [mul_add]
    exact lap_add ((wall_smooth g).mul (smooth f.property))
      ((wall_smooth g).mul (smooth z.property))
  map_smul' := by
    intro c f
    apply Subtype.ext
    change lap (wall g * (c • f.val)) = _
    rw [mul_smul_comm]
    exact lap_smul ((wall_smooth g).mul (smooth f.property)) c

theorem ker_le (hg : Allowed g) :
    LinearMap.ker ((restrict g d).comp (poissonMap g d)) ≤ LinearMap.ker (restrict g d) := by
  intro p hp
  have h := wall_dirichlet hg (smooth p.property)
  have he : field (lap (wall g * p.val))
      (lap_smooth ((wall_smooth g).mul (smooth p.property))).continuous = 0 := hp
  rw [he] at h
  have hz := h.injective (Dirichlet.zero g) hg
  have hc : Continuous (wall g * p.val) := (wall_smooth g).continuous.mul (smooth p.property).continuous
  apply LinearMap.mem_ker.mpr
  change field p.val (smooth p.property).continuous = 0
  apply Lp.ext
  apply field_ae.trans
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  have ha := field_ae (hf := hc)
  rw [hz] at ha
  filter_upwards [ha,Lp.coeFn_zero ℝ 2 (dx g),dx_ae g] with x h1 h2 hx
  have hm : wall g x * p.val x = 0 := h1.symm.trans h2
  exact (mul_eq_zero.mp hm).resolve_left ((wall_pos hg).mpr hx).ne'

theorem range_eq (hg : Allowed g) :
    LinearMap.range ((restrict g d).comp (poissonMap g d)) =
      LinearMap.range (restrict g d) := by
  refine Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _) ?_
  have h1 := Submodule.finrank_mono (ker_le (d := d) hg)
  have h2 := (restrict g d).finrank_range_add_finrank_ker
  have h3 := ((restrict g d).comp (poissonMap g d)).finrank_range_add_finrank_ker
  omega

theorem solve (hg : Allowed g) (hφ : φ ∈ polys g d) :
    ∃ p, ∃ hp : ContDiff ℝ ∞ p,
      field (lap (wall g * p)) (lap_smooth ((wall_smooth g).mul hp)).continuous =
        field φ (smooth hφ).continuous := by
  have hm : field φ (smooth hφ).continuous ∈ LinearMap.range (restrict g d) := ⟨⟨φ,hφ⟩,rfl⟩
  rw [← range_eq hg] at hm
  obtain ⟨p,hp⟩ := hm
  exact ⟨p,smooth p.property,hp⟩

end polys
end HeatSelection
