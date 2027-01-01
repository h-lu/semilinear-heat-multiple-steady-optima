module

public import HeatProof.Density

/-!
# First and second derivatives in the exact Dirichlet graph
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


abbrev Hessian (g : Geometry) := Fin g.n → Gradient g

/-- Witnesses of the reviewed Dirichlet graph, kept visible for passage to a limit. -/
def Jet (u : H g) (G : Gradient g) (D : Hessian g) (h : H g) : Prop :=
  ZeroTrace u G ∧ (∀ i j, WeakD j (G i) (D i j)) ∧ h = ∑ i, D i i

variable {u v h k : H g} {G A : Gradient g} {D B : Hessian g}

theorem Jet.dirichlet (hu : Jet u G D h) : Dirichlet u h := ⟨G,D,hu⟩

theorem Jet.sub (hu : Jet u G D h) (hv : Jet v A B k) : Jet (u-v) (G-A) (D-B) (h-k) :=
  ⟨hu.1.sub hv.1,fun i j => (hu.2.1 i j).sub (hv.2.1 i j),
    by simp only [hu.2.2,hv.2.2,Pi.sub_apply,Finset.sum_sub_distrib]⟩

theorem Jet.unique (hu : Jet u G D h) (hv : Jet u A B k) : G = A ∧ D = B ∧ h = k := by
  have he : G = A := funext fun i => (hu.1.1 i).unique (hv.1.1 i)
  subst A
  exact ⟨rfl,funext fun i => funext fun j => (hu.2.1 i j).unique (hv.2.1 i j),
    hu.dirichlet.unique hv.dirichlet⟩

theorem Jet.green (hu : Jet u G D h) :
    (∑ i, ‖G i‖ ^ 2) = -⟪u,h⟫_ℝ := by
  rw [hu.2.2,HeatSelection.green hu.1 hu.2.1,neg_neg]
  simp only [real_inner_self_eq_norm_sq]

theorem Jet.gradient_bound (hu : Jet u G D h) (hg : Allowed g) (i : Fin g.n) :
    ‖G i‖ ≤ (2 * g.R) * ‖h‖ := by
  have hr := hg.outer_pos
  have hi : ‖G i‖ ^ 2 ≤ ∑ j, ‖G j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖G j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hu.green] at hi
  have he := (hi.trans (neg_le_abs _)).trans (abs_real_inner_le_norm _ _)
  have hb := he.trans (mul_le_mul_of_nonneg_right (hu.1.poincare hg i) (norm_nonneg _))
  rcases (norm_nonneg (G i)).eq_or_lt with h|h
  · rw [← h]
    positivity
  apply (mul_le_mul_iff_right₀ h).mp
  linarith only [hb]

theorem Jet.second_bound (hu : Jet u G D h) (hg : Allowed g)
    {φ : Space g → ℝ} (hp : ContDiff ℝ ∞ φ)
    (he : u = field (wall g * φ) ((wall_smooth g).mul hp).continuous) (i j : Fin g.n) :
    ‖D i j‖ ≤ ‖h‖ := by
  have hw : ContDiff ℝ ∞ (wall g * φ) := (wall_smooth g).mul hp
  have hv : Jet u _ (hessian hw) (field (lap (wall g * φ)) (lap_smooth hw).continuous) :=
    ⟨he.symm ▸ wall_trace hg hp, fun i j => weakD_smooth (smooth_partial hw i) j, lap_field hw⟩
  obtain ⟨_,hd,hk⟩ := hu.unique hv
  rw [hd,hk]
  exact hessian_bound hg hp i j

theorem field_sub {φ ψ : Space g → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    field (φ - ψ) (hφ.sub hψ) = field φ hφ - field ψ hψ := by
  apply Lp.ext
  exact field_ae.trans (((field_ae (hf := hφ)).sub (field_ae (hf := hψ))).symm.trans
    (Lp.coeFn_sub _ _).symm)

theorem Jet.second_difference (hu : Jet u G D h) (hv : Jet v A B k) (hg : Allowed g)
    {φ ψ : Space g → ℝ} (hp : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ ψ)
    (he : u = field (wall g * φ) ((wall_smooth g).mul hp).continuous)
    (he' : v = field (wall g * ψ) ((wall_smooth g).mul hq).continuous) (i j : Fin g.n) :
    ‖D i j-B i j‖ ≤ ‖h-k‖ := by
  refine (hu.sub hv).second_bound hg (φ := φ-ψ) (hp.sub hq) ?_ i j
  rw [he,he',← field_sub]
  congr 1
  exact (mul_sub _ _ _).symm

end HeatSelection
