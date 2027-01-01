module

public import HeatProof.SteadyLinear

/-!
# Spatial bounds and the unique steady adjoint
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}

theorem Dirichlet.bounded (hd : Dirichlet a h) (hg : Allowed g) :
    BoundedBy a (smoothSize g ‖a‖ ‖h‖) := by
  have hy := (hd.frozen 0 1).linear zero_le_one
  have hh := hy.lag_bound hg one_pos le_rfl
    (M := ‖h‖) (Eventually.of_forall fun _ => by simp) (norm_nonneg _)
  simpa only [smoothSize,fourth_one,mul_one,div_one] using hh

theorem Steady.norm_bound (ha : Steady P a u) (hp : Model P) : ‖a‖ ≤ ‖u‖/gap g := by
  apply (le_div_iff₀' (gap_pos hp.geometry)).mpr
  simpa using ha.stability (Steady.zero hp) hp

theorem Steady.bound (ha : Steady P a u) (hp : Model P) (hu : ‖u‖ ≤ M) :
    BoundedBy a (smoothSize g (M/gap g) M) :=
  (ha.heat hp.geometry zero_le_one).unit_bound hp
    ((ha.norm_bound hp).trans (div_le_div_of_nonneg_right hu (gap_pos hp.geometry).le))
    (Eventually.of_forall fun _ => hu) ((norm_nonneg _).trans hu)

theorem steadyAdjoint_iff (hp : Model P) (Q : Coefficient K)
    (hQ : ∀ᵐ ξ ∂dx g, Q.val (a ξ) = deriv P.f (a ξ)) :
    SteadyAdjoint P a p ↔ Dirichlet p (Q.act a p - sourceField hp a) := by
  have he : ∀ᵐ ξ ∂dx g, (Q.act a p - sourceField hp a) ξ =
      deriv P.f (a ξ) * p ξ - source P a ξ := by
    filter_upwards [hQ,Lp.coeFn_sub (Q.act a p) (sourceField hp a), Q.act_ae a p,
      sourceField_ae hp a] with ξ h₁ h₂ h₃ h₄
    rw [h₂,Pi.sub_apply,h₃,h₁,h₄]
  constructor
  · rintro ⟨h,hd,hh⟩
    have h' : h = Q.act a p - sourceField hp a := by
      apply Lp.ext
      filter_upwards [he,hh] with ξ he hh
      linarith only [he,hh]
    rwa [← h']
  intro hd
  refine ⟨_,hd,?_⟩
  filter_upwards [he] with ξ h
  rw [h]
  ring

theorem BoundedBy.steady_adjoint (ha : BoundedBy a R) (hp : Model P) :
    ∃! p, SteadyAdjoint P a p := by
  obtain ⟨K,Q,hQ⟩ := hp.coefficient R
  have h : ∀ᵐ ξ ∂dx g, Q.val (a ξ) = deriv P.f (a ξ) := Eventually.mono ha fun _ hh => hQ _ hh
  obtain ⟨p,hd⟩ := Q.elliptic hp.geometry a (sourceField hp a)
  exact ⟨p,(steadyAdjoint_iff hp Q h).mpr hd,fun q hq =>
    Q.unique hp.geometry ((steadyAdjoint_iff hp Q h).mp hq) hd⟩

theorem SteadyAdjoint.bounded (ha : SteadyAdjoint P a p) (hp : Model P) :
    ∃ A : ℝ, 0 ≤ A ∧ BoundedBy p A := by
  obtain ⟨h,hh,_⟩ := ha
  exact ⟨_,mul_nonneg (nashFactor_pos g).le (by positivity),hh.bounded hp.geometry⟩

end HeatSelection
