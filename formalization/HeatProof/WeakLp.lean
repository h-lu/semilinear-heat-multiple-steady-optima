module

public import HeatProof.Weak
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Weak limit identification in square-integrable spaces

Closed convex pointwise constraints are weakly closed. Applying this
to countably many tail constraints identifies an almost everywhere limit
without a common growth majorant.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection



variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace WeakLimit

section

variable {u v : ℕ → E} {a b : E}

theorem add (hu : WeakLimit u a) (hv : WeakLimit v b) : WeakLimit (u+v) (a+b) := by
  intro w
  simp only [Pi.add_apply,inner_add_left]
  exact (hu w).add (hv w)

theorem neg (hu : WeakLimit u a) : WeakLimit (-u) (-a) := by
  intro w
  simp only [Pi.neg_apply,inner_neg_left]
  exact (hu w).neg

theorem smul (hu : WeakLimit u a) (c : ℝ) : WeakLimit (c • u) (c • a) := by
  intro w
  simp only [Pi.smul_apply,real_inner_smul_left]
  exact (hu w).const_mul _

variable [CompleteSpace E]

theorem functional (hu : WeakLimit u a) (f : E →L[ℝ] ℝ) :
    Tendsto (fun k => f (u k)) atTop (𝓝 (f a)) := by
  have h := hu ((InnerProductSpace.toDual ℝ E).symm f)
  simp_rw [real_inner_comm ((InnerProductSpace.toDual ℝ E).symm f) _,
    InnerProductSpace.toDual_symm_apply] at h
  exact h

theorem mem (hu : WeakLimit u a) {s : Set E} (hc : Convex ℝ s) (hs : IsClosed s)
    (hm : ∀ᶠ k in atTop, u k ∈ s) : a ∈ s := by
  by_contra hn
  obtain ⟨f,r,hf,ha⟩ := geometric_hahn_banach_closed_point hc hs hn
  exact (not_le.mpr ha) (le_of_tendsto (hu.functional f) (hm.mono fun _ hk => (hf _ hk).le))

end

variable [CompleteSpace E] {α : Type} [MeasurableSpace α] {μ : Measure α}
    {u : ℕ → Lp E 2 μ} {a : Lp E 2 μ}

theorem ae_mem (hu : WeakLimit u a) {s : α → Set E}
    (hc : ∀ x, Convex ℝ (s x)) (hs : ∀ x, IsClosed (s x))
    (hm : ∀ᶠ k in atTop, ∀ᵐ x ∂μ, u k x ∈ s x) : ∀ᵐ x ∂μ, a x ∈ s x := by
  let A := {v : Lp E 2 μ | ∀ᵐ x ∂μ, v x ∈ s x}
  have hA : Convex ℝ A := by
    intro v hv w hw c d hc' hd he
    change ∀ᵐ x ∂μ, (c • v + d • w : Lp E 2 μ) x ∈ s x
    change ∀ᵐ x ∂μ, v x ∈ s x at hv
    change ∀ᵐ x ∂μ, w x ∈ s x at hw
    filter_upwards [hv,hw,Lp.coeFn_add (c • v) (d • w),
      Lp.coeFn_smul c v,Lp.coeFn_smul d w] with x h1 h2 h3 h4 h5
    rw [h3,Pi.add_apply,h4,h5]
    exact hc x h1 h2 hc' hd he
  have hA' : IsClosed A := by
    apply isClosed_of_closure_subset
    intro v hv
    obtain ⟨p,hp,hl⟩ := mem_closure_iff_seq_limit.mp hv
    obtain ⟨τ,hτ,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
    have he : ∀ᵐ x ∂μ, ∀ n, p (τ n) x ∈ s x := ae_all_iff.mpr fun n => hp (τ n)
    change ∀ᵐ x ∂μ, v x ∈ s x
    filter_upwards [ht,he] with x hx h
    exact (hs x).mem_of_tendsto hx (Eventually.of_forall h)
  exact hu.mem hA hA' hm

theorem ae_eq (hu : WeakLimit u a) {b : α → E}
    (hb : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (b x))) : ⇑a =ᵐ[μ] b := by
  classical
  let r := fun k : ℕ => 1 / ((k:ℝ)+1)
  let P := fun k n x => ∀ m ≥ n, dist (u m x) (b x) ≤ r k
  have hd (k n : ℕ) : ∀ᵐ x ∂μ, P k n x → dist (a x) (b x) ≤ r k := by
    let s := fun x => if P k n x then Metric.closedBall (b x) (r k) else univ
    have hc (x) : Convex ℝ (s x) := by unfold s;split;exact convex_closedBall _ _;exact convex_univ
    have hs (x) : IsClosed (s x) := by unfold s;split;exact Metric.isClosed_closedBall;exact isClosed_univ
    have hm : ∀ᶠ m in atTop, ∀ᵐ x ∂μ, u m x ∈ s x := by
      filter_upwards [eventually_ge_atTop n] with m hm
      apply Eventually.of_forall
      intro x
      unfold s
      split
      · rename_i h
        exact Metric.mem_closedBall.mpr (h m hm)
      · exact mem_univ _
    filter_upwards [hu.ae_mem hc hs hm] with x hx
    intro hp
    simpa only [s,ite_eq_left hp,Metric.mem_closedBall] using hx
  have he := ae_all_iff.mpr fun k => ae_all_iff.mpr (hd k)
  filter_upwards [hb,he] with x hx h
  by_contra hne
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hx) (r k) (by unfold r; positivity))
  exact hk.not_ge (h k n (fun m hm => (hn m hm).le))

end WeakLimit
end HeatSelection
