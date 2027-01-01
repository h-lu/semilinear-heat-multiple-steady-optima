module

public import HeatProof.Tests

/-!
# Zero trace as a closed linear graph

Only derivatives of order one are used in taking the closure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


abbrev Gradient (g : Geometry) := Fin g.n → H g

variable {v w : H g} {G K : Gradient g}

/-- The simultaneous value and spatial partials of a smooth function. -/
def firstPair (φ : Space g → ℝ) (hφ : ContDiff ℝ ∞ φ) : H g × Gradient g :=
  (field φ hφ.continuous, fun i => field (partialAt i φ) (smooth_partial hφ i).continuous)

theorem firstPair_add {φ ψ : Space g → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    firstPair (φ+ψ) (hφ.add hψ) = firstPair φ hφ + firstPair ψ hψ := by
  apply Prod.ext
  · exact field_add hφ.continuous hψ.continuous
  · funext i
    simp only [firstPair, Prod.snd_add, Pi.add_apply]
    convert field_add (smooth_partial hφ i).continuous (smooth_partial hψ i).continuous using 2
    exact partial_add hφ hψ

theorem firstPair_smul {φ : Space g → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) :
    firstPair (c • φ) (contDiff_const.smul hφ) = c • firstPair φ hφ := by
  apply Prod.ext
  · exact field_smul hφ.continuous c
  · funext i
    simp only [firstPair]
    convert field_smul (smooth_partial hφ i).continuous c using 2
    exact partial_smul hφ c

theorem firstPair_zero (g : Geometry) :
    firstPair (0 : Space g → ℝ) contDiff_const = 0 := by
  apply Prod.ext
  · exact field_zero g
  · funext i
    have h : partialAt i (0 : Space g → ℝ) = 0 := by funext x; simp [partialAt]
    simp only [firstPair, Prod.snd_zero, Pi.zero_apply]
    apply Lp.ext
    apply field_ae.trans
    rw [h]
    exact (Lp.coeFn_zero _ _ _).symm

/-- Interior smooth tests as pairs in the state and gradient product. -/
def testPairs (g : Geometry) : Submodule ℝ (H g × Gradient g) where
  carrier := {p | ∃ φ, ∃ h : Test (domain g) φ, firstPair φ h.1 = p}
  zero_mem' := ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, firstPair_zero _⟩
  add_mem' := by
    rintro _ _ ⟨φ,hφ,rfl⟩ ⟨ψ,hψ,rfl⟩
    exact ⟨φ+ψ, hφ.add hψ, firstPair_add hφ.1 hψ.1⟩
  smul_mem' := by
    rintro c _ ⟨φ,hφ,rfl⟩
    exact ⟨c • φ, hφ.smul c, firstPair_smul hφ.1 c⟩

theorem trace_iff : ZeroTrace v G ↔ (v,G) ∈ (testPairs g).topologicalClosure := by
  change ZeroTrace v G ↔ (v,G) ∈ closure (testPairs g : Set (H g × Gradient g))
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨_,φ,hφ,hv,hG⟩
    refine ⟨fun k => firstPair (φ k) (hφ k).1, fun k => ⟨_, hφ k, rfl⟩, ?_⟩
    refine ((field_limit fun k => (hφ k).1.continuous).mpr hv).prodMk_nhds ?_
    exact tendsto_pi_nhds.mpr fun i =>
      (field_limit fun k => (smooth_partial (hφ k).1 i).continuous).mpr (hG i)
  · rintro ⟨p,hp,h⟩
    have ha (i : Fin g.n) : WeakD i v (G i) := by
      apply WeakD.limit (a := fun k => (p k).1) (b := fun k => (p k).2 i) _
        h.fst_nhds (h.snd_nhds.apply_nhds i)
      intro k
      obtain ⟨φ, hφ, he⟩ := hp k
      rw [← he]
      exact weakD_smooth hφ.1 i
    change ∀ k, ∃ φ, ∃ hφ : Test (domain g) φ, firstPair φ hφ.1 = p k at hp
    choose φ hφ hEq using hp
    have hp' : (fun k => firstPair (φ k) (hφ k).1) = p := funext hEq
    rw [← hp'] at h
    exact ⟨ha, φ, hφ, (field_limit fun k => (hφ k).1.continuous).mp h.fst_nhds,
      fun i => (field_limit fun k => (smooth_partial (hφ k).1 i).continuous).mp
        (h.snd_nhds.apply_nhds i)⟩

theorem ZeroTrace.zero (g : Geometry) : ZeroTrace (0 : H g) 0 :=
  trace_iff.mpr (Submodule.zero_mem _)

theorem ZeroTrace.add (h : ZeroTrace v G) (h' : ZeroTrace w K) :
    ZeroTrace (v+w) (G+K) :=
  trace_iff.mpr ((testPairs g).topologicalClosure.add_mem (trace_iff.mp h) (trace_iff.mp h'))

theorem ZeroTrace.sub (h : ZeroTrace v G) (h' : ZeroTrace w K) :
    ZeroTrace (v-w) (G-K) :=
  trace_iff.mpr ((testPairs g).topologicalClosure.sub_mem (trace_iff.mp h) (trace_iff.mp h'))

theorem ZeroTrace.smul (h : ZeroTrace v G) (c : ℝ) :
    ZeroTrace (c • v) (c • G) :=
  trace_iff.mpr ((testPairs g).topologicalClosure.smul_mem c (trace_iff.mp h))

theorem ZeroTrace.limit {u : ℕ → H g} {A : ℕ → Gradient g} (h : ∀ k, ZeroTrace (u k) (A k))
    (hu : Tendsto u atTop (𝓝 v)) (hA : ∀ i, Tendsto (fun k => A k i) atTop (𝓝 (G i))) :
    ZeroTrace v G :=
  trace_iff.mpr (isClosed_closure.mem_of_tendsto
    (hu.prodMk_nhds (tendsto_pi_nhds.mpr hA)) (Eventually.of_forall fun k => trace_iff.mp (h k)))

theorem ZeroTrace.integrationByParts {i : Fin g.n} {z : H g} (h : ZeroTrace v G)
    (hw : WeakD i w z) : ⟪v,z⟫_ℝ = -⟪G i,w⟫_ℝ := by
  obtain ⟨_, φ, hφ, hv, hG⟩ := h
  have hv' := (field_limit fun k => (hφ k).1.continuous).mpr hv
  have hG' := (field_limit fun k => (smooth_partial (hφ k).1 i).continuous).mpr (hG i)
  refine tendsto_nhds_unique (hv'.inner tendsto_const_nhds) ?_
  exact (hG'.inner tendsto_const_nhds).neg.congr'
    (Eventually.of_forall fun k => (weakD_iff.mp hw (φ k) (hφ k)).symm)

end HeatSelection
