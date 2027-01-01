module

public import HeatProof.WeakPair

/-!
# Pointwise maximality for space-time limits

Use the elliptic resolvent on the sum of the two candidate limits.
The monotonicity inequality yields minus a squared distance in L².
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {s T : ℝ}

theorem drift_lift_nonneg (hp : Model P) {y w a b : L2time s T (H g)}
    (hy : ∀ᵐ r ∂dt s T, Drift P (y r) (w r)) (ha : ∀ᵐ r ∂dt s T, Drift P (a r) (b r)) :
    0 ≤ ⟪w-b,y-a⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hy,ha,Lp.coeFn_sub y a,Lp.coeFn_sub w b] with r h1 h2 h3 h4
  rw [h3,h4,Pi.sub_apply,Pi.sub_apply,real_inner_comm]
  exact h1.nonnegative h2 hp

theorem drift_lift_limit (hp : Model P) {y w : ℕ → L2time s T (H g)} {a b : L2time s T (H g)}
    (hy : ∀ n, ∀ᵐ r ∂dt s T, Drift P (y n r) (w n r))
    (ha : Tendsto y atTop (𝓝 a)) (hb : WeakLimit w b) :
    ∀ᵐ r ∂dt s T, Drift P (a r) (b r) := by
  let L := resolve_lipschitz hp zero_lt_one
  let p := L.compLp (resolve_zero hp zero_lt_one) (a+b)
  let q := a+b-p
  have hq : ∀ᵐ r ∂dt s T, Drift P (p r) (q r) := by
    filter_upwards [L.coeFn_compLp (resolve_zero hp zero_lt_one) (a+b),Lp.coeFn_sub (a+b) p]
      with r h1 h2
    have he : p r = resolve hp zero_lt_one ((a+b) r) := h1
    rw [show q r = _ from h2,Pi.sub_apply,he]
    simpa only [yosida,inv_one,one_smul] using resolve_graph hp zero_lt_one ((a+b) r)
  have hs := (hb.sub (weak_of_strong (tendsto_const_nhds (x := q)))).pair (ha.sub_const p)
  have hi : 0 ≤ ⟪b-q,a-p⟫_ℝ :=
    ge_of_tendsto hs (Eventually.of_forall fun n => drift_lift_nonneg hp (hy n) hq)
  rw [show b-q = -(a-p) by unfold q; abel,inner_neg_left,real_inner_self_eq_norm_sq] at hi
  have he : a = p := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (neg_nonneg.mp hi) (sq_nonneg _))))
  have he' : b = q := by unfold q;rw [← he];abel
  rwa [he,he']

section Integral

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {v : ℕ → L2time s T E} {w : L2time s T E}

theorem time_integral_pairing (y : L2time s T E) (c : E) :
    ⟪∫ r, y r ∂dt s T,c⟫_ℝ = ⟪y,Lp.const 2 (dt s T) c⟫_ℝ := by
  rw [real_inner_comm,← integral_inner ((Lp.memLp _).integrable (by norm_num)),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 (dt s T) c] with r hr
  rw [hr,Function.const_apply,real_inner_comm]

theorem WeakLimit.integral (h : WeakLimit v w) {t : ℝ} (ht : t ≤ T) :
    WeakLimit (fun n => ∫ r, v n r ∂dt s t) (∫ r, w r ∂dt s t) := by
  have he (u : L2time s T E) (x : E) :
      ⟪∫ r, u r ∂dt s t,x⟫_ℝ =
        ⟪segment E le_rfl ht u,Lp.const 2 (dt s t) x⟫_ℝ := by
    rw [← time_integral_pairing,integral_congr_ae (segment_ae le_rfl ht u)]
  intro x
  simp_rw [he]
  exact h.map (segment E le_rfl ht) _

theorem primitive_limit {u : ℕ → ℝ → E} {z : ℝ → E}
    (h : WeakLimit v w) (hz : ∀ t ∈ Icc s T, Tendsto (fun n => u n t) atTop (𝓝 (z t)))
    (hp : ∀ n, Primitive s T (u n) (v n)) : Primitive s T z w := by
  refine ⟨(Lp.memLp w).integrable (by norm_num),fun t ht => ?_⟩
  have hs := hz s (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hl := (weak_of_strong hs).add (h.integral ht.2)
  have he : (fun k => u k t) = (fun k => u k s) + (fun k => ∫ r, v k r ∂dt s t) :=
    funext fun k => (hp k).2 _ ht
  have ht' := weak_of_strong (hz t ht)
  rw [he] at ht'
  exact ht'.unique hl

end Integral
end HeatSelection
