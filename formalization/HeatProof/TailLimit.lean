module

public import HeatProof.TailPair

/-!
# Choice of the distant truncation before the optimizer's terminal layer
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T r μ η C δ R S K B L : ℝ}
    {y z p v q h l : Path g} {u : Input g} {w : Representative g} {c : U g}
    {D : Linearized P a b} {hp : Model P}
variable {N A J d ε τ U : ℝ} {F : Path g} {V : Input g}

variable {α κ : ℝ} {X Y G : Path g} {hg : Allowed g}

theorem exp_drift_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fun N : ℝ => Real.exp (-(k*N))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)

theorem tailBound_zero {k : ℝ} (hμ : 2*α < μ) (hk : 4*α < k) (K C J L : ℝ) :
    Tendsto (fun N => tailBound α L N μ k K C J) atTop (𝓝 0) := by
  have ha := exp_drift_zero (show 0 < 2*μ-4*α by linarith)
  have hb := exp_drift_zero (sub_pos.mpr hk)
  have hh := (((ha.const_mul (K^2)).add (hb.const_mul (J^2))).add
    (ha.const_mul (C^2*K^2/k^2))).const_mul (Real.exp (2*α*L))
  simp only [mul_zero,add_zero] at hh
  apply hh.congr
  intro N
  have h₁ : Real.exp (α*(L+2*N))^2 * Real.exp (-μ*N)^2 =
      Real.exp (2*α*L)*Real.exp (-((2*μ-4*α)*N)) := by
    rw [sq,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have h₂ : Real.exp (α*(L+2*N))^2 * Real.exp (-k*N) =
      Real.exp (2*α*L)*Real.exp (-((k-4*α)*N)) := by
    rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  unfold tailBound
  linear_combination
    -(K^2+C^2*K^2/k^2) * h₁ - J^2 * h₂

theorem WellRate.tail (hr : WellRate P a R K μ)
    (hK : 0 ≤ K) (hμ : 0 ≤ μ) (hη : 0 < η) :
    ∃ δ H₀ : ℝ, 0 < δ ∧ 0 < H₀ ∧ ∀ ⦃L T N : ℝ⦄ ⦃x : H g⦄ ⦃u : Input g⦄ ⦃y z : Path g⦄,
      H₀ ≤ N → 6*N ≤ T → BoundedBy x R → dist x a ≤ δ → Optimal P T x u z →
      (∀ r ∈ Icc 0 (2*N), dist (z r) a < η) ∧
      (∀ r ∈ Icc (L+N) (L+3*N), dist (joinAt L y z r) a ≤ K * Real.exp (-μ*N)) := by
  obtain ⟨δ,H₀,hδ,h₀,h⟩ := hr η hη
  refine ⟨δ,H₀,hδ,h₀,?_⟩
  intro L T N x u y z hn ht hx hd hz
  have hN := h₀.trans_le hn
  have hh := h (by linarith only [hn,ht,hN]) hx hd hz
  constructor
  · exact fun r hr => (hh r ⟨hr.1,by linarith only [hr.2,ht,hN]⟩).1
  intro r hr
  have hr' : N ≤ r-L := by linarith only [hr.1]
  rw [joinAt,ite_eq_right (by linarith only [hr',hN])]
  exact ((hh (r-L) ⟨hN.le.trans hr',by linarith only [hr.2,ht]⟩).2 (hn.trans hr')).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr'
      (neg_nonpos.mpr hμ))) hK)

end HeatSelection
