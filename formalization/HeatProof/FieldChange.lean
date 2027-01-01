module

public import HeatProof.Triple

/-!
# Transport of the weak Dirichlet graph by a real linear change of scalar field
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}



variable {𝕜 𝕝 : Type} [RCLike 𝕜] [RCLike 𝕝]
    {x y : Lp 𝕜 2 (dx g)} {G : Fin g.n → Lp 𝕜 2 (dx g)} {i : Fin g.n}

theorem pairing_map (L : 𝕜 →L[ℝ] 𝕝) (x : Lp 𝕜 2 (dx g))
    {φ : Space g → ℝ} (hφ : Continuous φ) :
    (∫ ξ, φ ξ • (L.compLpL 2 (dx g) x) ξ ∂dx g) =
      L (∫ ξ, φ ξ • x ξ ∂dx g) := by
  rw [← L.integral_comp_comm (test_pairing_integrable hφ x)]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL x] with ξ h
  rw [h,map_smul]

theorem WeakD.map (hx : WeakD i x y) (L : 𝕜 →L[ℝ] 𝕝) :
    WeakD i (L.compLpL 2 (dx g) x) (L.compLpL 2 (dx g) y) := by
  intro φ hφ
  rw [pairing_map L _ hφ.1.continuous,pairing_map L _ (smooth_partial hφ.1 i).continuous,
    hx φ hφ,map_neg]

theorem field_map (L : 𝕜 →L[ℝ] 𝕝) {φ : Space g → 𝕜} (hφ : Continuous φ) :
    L.compLpL 2 (dx g) (field φ hφ) = field (L ∘ φ) (L.continuous.comp hφ) := by
  apply Lp.ext
  exact (L.coeFn_compLpL _).trans (((field_ae (hf := hφ)).fun_comp L).trans field_ae.symm)

theorem partial_post (L : 𝕜 →L[ℝ] 𝕝) {φ : Space g → 𝕜} (hφ : ContDiff ℝ ∞ φ) (i : Fin g.n) :
    partialAt i (L ∘ φ) = L ∘ partialAt i φ := by
  funext ξ
  rw [partialAt,(L.hasFDerivAt.comp ξ ((hφ.differentiable (by simp) ξ).hasFDerivAt)).fderiv]
  rfl

theorem mapped_limit (L : 𝕜 →L[ℝ] 𝕝) {φ : ℕ → Space g → 𝕜}
    (hc : ∀ k, Continuous (φ k))
    (h : Tendsto (fun k => eLpNorm (fun ξ => φ k ξ - x ξ) 2 (dx g)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun ξ => (L ∘ φ k) ξ - (L.compLpL 2 (dx g) x) ξ)
      2 (dx g)) atTop (𝓝 0) := by
  refine (field_limit (fun k => L.continuous.comp (hc k))).mp ?_
  have hm := ((L.compLpL 2 (dx g)).continuous.tendsto x).comp ((field_limit hc).mpr h)
  exact hm.congr fun k => field_map L (hc k)

theorem ZeroTrace.map (hx : ZeroTrace x G) (L : 𝕜 →L[ℝ] 𝕝) :
    ZeroTrace (L.compLpL 2 (dx g) x) (fun i => L.compLpL 2 (dx g) (G i)) := by
  obtain ⟨hd,φ,hφ,hx,hG⟩ := hx
  refine ⟨fun i => (hd i).map L,fun k => L ∘ φ k,fun k => ?_,
    mapped_limit L (fun k => (hφ k).1.continuous) hx,fun i => ?_⟩
  · exact ⟨L.contDiff.comp (hφ k).1,(hφ k).2.1.comp_left L.map_zero,
      (tsupport_comp_subset L.map_zero _).trans (hφ k).2.2⟩
  simp_rw [partial_post L (hφ _).1]
  exact mapped_limit L (fun k => (smooth_partial (hφ k).1 i).continuous) (hG i)

theorem Dirichlet.map (hx : Dirichlet x y) (L : 𝕜 →L[ℝ] 𝕝) :
    Dirichlet (L.compLpL 2 (dx g) x) (L.compLpL 2 (dx g) y) := by
  obtain ⟨_,_,hG,hD,rfl⟩ := hx
  exact ⟨_,_,hG.map L,fun i j => (hD i j).map L,map_sum _ _ _⟩

end HeatSelection
