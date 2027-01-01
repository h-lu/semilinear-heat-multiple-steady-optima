module

public import HeatProof.Graph

/-!
# Strong Poisson solvability on the ball

Only the prescribed distributional derivatives and test closure are used.
The approximation is strong in H², including all mixed derivatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


theorem cauchy_by_comparison {α β : Type} [MetricSpace α] [MetricSpace β]
    {a : ℕ → α} {b : ℕ → β} {K : ℝ} (ha : CauchySeq a) (hK : 0 < K)
    (h : ∀ m n, dist (b m) (b n) ≤ K * dist (a m) (a n)) : CauchySeq b := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ha (ε/K) (div_pos hε hK)
  refine ⟨N,fun m hm n hn => (h m n).trans_lt ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hK).mp (hN m hm n hn)

variable {u h : ℕ → H g} {G : ℕ → Gradient g} {D : ℕ → Hessian g}

theorem Jet.cauchy (hg : Allowed g) (hj : ∀ k, Jet (u k) (G k) (D k) (h k))
    (hh : CauchySeq h) :
    CauchySeq u ∧ ∀ i, CauchySeq (fun k => G k i) := by
  constructor
  · apply cauchy_by_comparison hh (inv_pos.mpr (gap_pos hg))
    intro m n
    rw [dist_eq_norm,dist_eq_norm,le_inv_mul_iff₀ (gap_pos hg)]
    exact ((hj m).sub (hj n)).dirichlet.gap_norm hg
  · intro i
    apply cauchy_by_comparison hh (mul_pos (by norm_num : (0:ℝ) < 2) hg.outer_pos)
    intro m n
    rw [dist_eq_norm,dist_eq_norm]
    exact ((hj m).sub (hj n)).gradient_bound hg i

theorem Jet.limit (hj : ∀ k, Jet (u k) (G k) (D k) (h k))
    {v a : H g} {A : Gradient g} {B : Hessian g}
    (hu : Tendsto u atTop (𝓝 v)) (hh : Tendsto h atTop (𝓝 a))
    (hG : ∀ i, Tendsto (fun k => G k i) atTop (𝓝 (A i)))
    (hD : ∀ i j, Tendsto (fun k => D k i j) atTop (𝓝 (B i j))) :
    Jet v A B a := by
  refine ⟨ZeroTrace.limit (fun k => (hj k).1) hu hG,
    fun i j => WeakD.limit (fun k => (hj k).2.1 i j) (hG i) (hD i j),?_⟩
  have he : h = fun k => ∑ i, D k i i := funext fun k => (hj k).2.2
  rw [he] at hh
  exact tendsto_nhds_unique hh (tendsto_finsetSum _ fun i _ => hD i i)

theorem poisson_jet (hg : Allowed g) (f : H g) :
    ∃ v A B, Jet v A B f ∧ ∀ i j, ‖B i j‖ ≤ ‖f‖ := by
  obtain ⟨h,hmem,hh⟩ := mem_closure_iff_seq_limit.mp (lap_dense hg f)
  choose φ hp he using hmem
  let u := fun k => field (wall g * φ k) ((wall_smooth g).mul (hp k)).continuous
  have hd : ∀ k, Dirichlet (u k) (h k) := by
    intro k
    rw [← he k]
    exact wall_dirichlet hg (hp k)
  choose G D hj using hd
  change ∀ k, Jet (u k) (G k) (D k) (h k) at hj
  obtain ⟨hu,hG⟩ := Jet.cauchy hg hj hh.cauchySeq
  have hD (i j : Fin g.n) : CauchySeq (fun k => D k i j) := by
    apply cauchy_by_comparison hh.cauchySeq zero_lt_one
    intro m n
    rw [one_mul,dist_eq_norm,dist_eq_norm]
    exact (hj m).second_difference (hj n) hg (hp m) (hp n) rfl rfl i j
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hu
  choose A hA using fun i => cauchySeq_tendsto_of_complete (hG i)
  choose B hB using fun i j => cauchySeq_tendsto_of_complete (hD i j)
  refine ⟨v,A,B,Jet.limit hj hv hh hA hB,fun i j => ?_⟩
  exact le_of_tendsto_of_tendsto' (hB i j).norm hh.norm fun k =>
    (hj k).second_bound hg (hp k) rfl i j

theorem poisson_exists (hg : Allowed g) (f : H g) : ∃! u, Dirichlet u f := by
  obtain ⟨u,_,_,hu,_⟩ := poisson_jet hg f
  exact ⟨u,hu.dirichlet,fun _ hv => hv.injective hu.dirichlet hg⟩

theorem Jet.hessian_le {v f : H g} {A : Gradient g} {B : Hessian g}
    (hj : Jet v A B f) (hg : Allowed g) (i j : Fin g.n) : ‖B i j‖ ≤ ‖f‖ := by
  obtain ⟨u,G,D,hu,hD⟩ := poisson_jet hg f
  have he := hj.dirichlet.injective hu.dirichlet hg
  subst u
  rw [(hj.unique hu).2.1]
  exact hD i j

end HeatSelection
