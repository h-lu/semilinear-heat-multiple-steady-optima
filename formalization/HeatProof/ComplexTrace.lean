module

public import HeatProof.FieldChange

/-!
# Addition before and after complexification of the trace
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {𝕜 : Type} [RCLike 𝕜] {x y u v : Lp 𝕜 2 (dx g)}
    {G J : Fin g.n → Lp 𝕜 2 (dx g)} {i : Fin g.n}

theorem pairing_add {φ : Space g → ℝ} (hc : Continuous φ) (u v : Lp 𝕜 2 (dx g)) :
    (∫ ξ, φ ξ • (u+v) ξ ∂dx g) = (∫ ξ, φ ξ • u ξ ∂dx g) + ∫ ξ, φ ξ • v ξ ∂dx g := by
  rw [← integral_add (test_pairing_integrable hc u) (test_pairing_integrable hc v)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u v] with ξ h
  rw [h,Pi.add_apply,smul_add]

theorem WeakD.plus (hx : WeakD i x u) (hy : WeakD i y v) : WeakD i (x+y) (u+v) := by
  intro φ hφ
  rw [pairing_add hφ.1.continuous,pairing_add (smooth_partial hφ.1 i).continuous,
    hx φ hφ,hy φ hφ,neg_add]

theorem sum_limit {φ ψ : ℕ → Space g → 𝕜} (hc : ∀ k, Continuous (φ k))
    (hd : ∀ k, Continuous (ψ k))
    (h : Tendsto (fun k => eLpNorm (fun ξ => φ k ξ - x ξ) 2 (dx g)) atTop (𝓝 0))
    (h' : Tendsto (fun k => eLpNorm (fun ξ => ψ k ξ - y ξ) 2 (dx g)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun ξ => (φ k + ψ k) ξ - (x+y) ξ)
      2 (dx g)) atTop (𝓝 0) := by
  refine (field_limit (fun k => (hc k).add (hd k))).mp ?_
  apply (((field_limit hc).mpr h).add ((field_limit hd).mpr h')).congr
  intro k
  exact Lp.ext ((Lp.coeFn_add _ _).trans (((field_ae (hf := hc k)).add
    (field_ae (hf := hd k))).trans field_ae.symm))

theorem ZeroTrace.plus (hx : ZeroTrace x G) (hy : ZeroTrace y J) : ZeroTrace (x+y) (G+J) := by
  obtain ⟨hd,φ,hφ,hx,hG⟩ := hx
  obtain ⟨he,ψ,hψ,hy,hJ⟩ := hy
  refine ⟨fun i => (hd i).plus (he i),fun k => φ k+ψ k,fun k =>
    ⟨(hφ k).1.add (hψ k).1,(hφ k).2.1.add (hψ k).2.1,
      (tsupport_add _ _).trans (union_subset (hφ k).2.2 (hψ k).2.2)⟩,
    sum_limit (fun k => (hφ k).1.continuous) (fun k => (hψ k).1.continuous) hx hy,fun i => ?_⟩
  have h (k : ℕ) : partialAt i (φ k+ψ k) = partialAt i (φ k)+partialAt i (ψ k) := by
    funext ξ
    simp only [partialAt,fderiv_add ((hφ k).1.differentiable (by simp) ξ)
      ((hψ k).1.differentiable (by simp) ξ),add_apply,Pi.add_apply]
  simp_rw [h]
  exact sum_limit (fun k => (smooth_partial (hφ k).1 i).continuous)
    (fun k => (smooth_partial (hψ k).1 i).continuous) (hG i) (hJ i)

theorem Dirichlet.plus (hx : Dirichlet x u) (hy : Dirichlet y v) : Dirichlet (x+y) (u+v) := by
  obtain ⟨G,A,hG,hA,rfl⟩ := hx
  obtain ⟨J,B,hJ,hB,rfl⟩ := hy
  exact ⟨_,_,hG.plus hJ,fun i j => (hA i j).plus (hB i j), (Finset.sum_add_distrib).symm⟩

end HeatSelection
