module

public import HeatProof.Spatial

/-!
# Extension by zero, restriction and the actual observation

Work directly on the spatial L² equivalence classes of (1.1)–(1.2).
The two control operators are adjoints and extension is isometric.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


section Restriction

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} {s : Set X}
  {𝕜 : Type} [RCLike 𝕜]

theorem cut_norm (h : ν ≤ μ) (v : Lp 𝕜 2 μ) :
    ‖((Lp.memLp v).mono_measure h).toLp v‖ ≤ ‖v‖ := by
  rw [Lp.norm_toLp, Lp.norm_def v]
  exact ENNReal.toReal_mono (Lp.memLp v).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ h)

/-- Restrict a spatial square-integrable class to a smaller measure. -/
def cut (h : ν ≤ μ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun v => ((Lp.memLp v).mono_measure h).toLp v
      map_add' := by
        intro a b
        apply Lp.ext
        refine MemLp.coeFn_toLp _ |>.trans ?_
        refine ((Lp.coeFn_add a b).filter_mono (ae_mono h)).trans ?_
        exact ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans
          (Lp.coeFn_add _ _).symm
      map_smul' := by
        intro c a
        apply Lp.ext
        refine MemLp.coeFn_toLp _ |>.trans ?_
        refine ((Lp.coeFn_smul c a).filter_mono (ae_mono h)).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
        filter_upwards [((Lp.memLp a).mono_measure h).coeFn_toLp] with ξ hξ
        simp only [Pi.smul_apply, hξ, RingHom.id_apply] }
    1 (by intro v; rw [one_mul]; exact cut_norm h v)

theorem cut_ae (h : ν ≤ μ) (v : Lp 𝕜 2 μ) : ⇑(cut h v) =ᵐ[ν] v :=
  ((Lp.memLp v).mono_measure h).coeFn_toLp

theorem norm_cut_le (h : ν ≤ μ) (v : Lp 𝕜 2 μ) : ‖cut h v‖ ≤ ‖v‖ := cut_norm h v

theorem extend_mem (hs : MeasurableSet s) (h : μ.restrict s = ν) (v : Lp 𝕜 2 ν) :
    MemLp (s.indicator (⇑v)) 2 μ :=
  (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (by rw [h]; exact Lp.memLp _)

theorem extend_eq (hs : MeasurableSet s) (h : μ.restrict s = ν)
    {v w : X → 𝕜} (e : v =ᵐ[ν] w) : s.indicator v =ᵐ[μ] s.indicator w :=
  (ae_eq_restrict_iff_indicator_ae_eq hs).mp (by rw [h]; exact e)

def extendField (hs : MeasurableSet s) (h : μ.restrict s = ν) (v : Lp 𝕜 2 ν) :
    Lp 𝕜 2 μ := (extend_mem hs h v).toLp _

theorem extendField_ae (hs : MeasurableSet s) (h : μ.restrict s = ν) (v : Lp 𝕜 2 ν) :
    ⇑(extendField hs h v) =ᵐ[μ] s.indicator (⇑v) := MemLp.coeFn_toLp _

/-- Extension by zero on the exact supporting set of a restricted measure. -/
def extend (hs : MeasurableSet s) (h : μ.restrict s = ν) :
    Lp 𝕜 2 ν →ₗᵢ[𝕜] Lp 𝕜 2 μ where
  toFun := extendField hs h
  map_add' := by
    intro a b
    apply Lp.ext
    refine (extendField_ae hs h _).trans ((extend_eq hs h (Lp.coeFn_add a b)).trans ?_)
    rw [Set.indicator_add']
    exact ((extendField_ae hs h a).add (extendField_ae hs h b)).symm.trans
      (Lp.coeFn_add _ _).symm
  map_smul' := by
    intro c a
    apply Lp.ext
    refine (extendField_ae hs h _).trans ((extend_eq hs h (Lp.coeFn_smul c a)).trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [extendField_ae hs h a] with ξ hξ
    change s.indicator (fun x => c • a x) ξ = c • extendField hs h a ξ
    rw [Set.indicator_const_smul, hξ]
  norm_map' := by
    intro a
    change ‖extendField hs h a‖ = ‖a‖
    rw [extendField,Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      h,Lp.norm_def]

theorem extend_ae (hs : MeasurableSet s) (h : μ.restrict s = ν) (v : Lp 𝕜 2 ν) :
    ⇑(extend hs h v) =ᵐ[μ] s.indicator (⇑v) := extendField_ae hs h v

theorem extend_inner (hs : MeasurableSet s) (h : μ.restrict s = ν) (h' : ν ≤ μ)
    (v : Lp ℝ 2 ν) (a : Lp ℝ 2 μ) :
    ⟪extend hs h v, a⟫_ℝ = ⟪v, cut h' a⟫_ℝ := by
  simp only [L2.inner_def, Real.inner_apply]
  calc
    _ = ∫ x, s.indicator (fun z => v z * a z) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [extend_ae hs h v] with x hx
      rw [hx]
      by_cases hxs : x ∈ s <;> simp [hxs]
    _ = _ := by
      rw [integral_indicator hs, h]
      apply integral_congr_ae
      filter_upwards [cut_ae h' a] with x hx
      rw [hx]

end Restriction

theorem actuator_restrict (hg : Allowed g) : (dx g).restrict (actuator g) = du g :=
  Measure.restrict_restrict_of_subset (Metric.ball_subset_ball hg.2.2.2.le)

theorem exterior_restrict (g : Geometry) : (dx g).restrict (exterior g) = dz g :=
  Measure.restrict_restrict_of_subset sdiff_subset

/-- B from the article. -/
def inject (hg : Allowed g) : U g →ₗᵢ[ℝ] H g :=
  extend (actuator_measurable g) (actuator_restrict hg)

theorem inject_ae (hg : Allowed g) (v : U g) :
    ⇑(inject hg v) =ᵐ[dx g] (actuator g).indicator (⇑v) :=
  extend_ae _ _ _

theorem inject_inner (hg : Allowed g) (v : U g) (a : H g) :
    ⟪inject hg v,a⟫_ℝ = ⟪v,cut (du_le_dx hg) a⟫_ℝ :=
  extend_inner _ _ _ _ _

/-- Observation space. -/
abbrev Z (g : Geometry) := Lp ℝ 2 (dz g)

/-- C from the article. -/
def observe (g : Geometry) : H g →L[ℝ] Z g := cut (dz_le_dx g)

theorem observe_ae (x : H g) : ⇑(observe g x) =ᵐ[dz g] x := cut_ae _ _

theorem observe_le (x : H g) : ‖observe g x‖ ≤ ‖x‖ := norm_cut_le _ _

/-- C* from the article. -/
def liftObs (g : Geometry) : Z g →ₗᵢ[ℝ] H g :=
  extend (exterior_measurable g) (exterior_restrict g)

theorem liftObs_ae (z : Z g) :
    ⇑(liftObs g z) =ᵐ[dx g] (exterior g).indicator (⇑z) :=
  extend_ae _ _ _

theorem liftObs_inner (z : Z g) (a : H g) :
    ⟪liftObs g z,a⟫_ℝ = ⟪z,observe g a⟫_ℝ := extend_inner _ _ _ _ _

end HeatSelection
