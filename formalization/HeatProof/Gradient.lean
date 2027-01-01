module

public import HeatProof.Distance

/-!
# Bounding the cost increment with the unrestricted control gradient
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

variable {p q l w : Path g} {hp : Model P} {A N : ℝ}

def controlGradient (hg : Allowed g) (u : Input g) (p : Path g) : Input g :=
  fun r => u r + cut (du_le_dx hg) (p r)

theorem gradient_mem (hg : Allowed g) (hu : MemLp u 2 (dt s T))
    (hp : ContinuousOn p (Icc s T)) :
    MemLp (controlGradient hg u p) 2 (dt s T) :=
  hu.add (dt_memLp ((cut (du_le_dx hg)).continuous.comp_continuousOn hp) 2)

theorem Model.running_change (hp : Model P) (x c : H g) (U V : HeatSelection.U g) :
    running P x V - running P c U =
      ⟪U,V-U⟫_ℝ + ‖V-U‖^2/2 + ⟪sourceField hp c,x-c⟫_ℝ +
      P.β/2 * ‖observe g (x-c)‖^2 := by
  have he := hp.source_variation x c V
  have h₁ := norm_add_sq_real U (V-U)
  rw [add_sub_cancel] at h₁
  unfold running at *
  linarith only [he,h₁]

theorem gradient_point {B J D E₀ N₀ H₀ : H g}
    (hp : Model P) (ht : TaylorBound P R L) (U V : HeatSelection.U g)
    (hc : BoundedBy c R) (hx : BoundedBy x R)
    (hj : Reaction P c J) (hb : Reaction P x B) (hD : BoundedBy D A)
    (hE : ∀ᵐ ξ ∂dx g, -E₀ ξ - N₀ ξ + deriv P.f (c ξ) * D ξ = source P c ξ)
    (hn : Dirichlet D N₀) (hg : Dirichlet (x-c) H₀) :
    ⟪D,inject hp.geometry (V-U) + H₀ - (B-J)⟫_ℝ + ⟪E₀,x-c⟫_ℝ ≤
      ⟪U + cut (du_le_dx hp.geometry) D,V-U⟫_ℝ + ‖V-U‖^2/2 +
      (P.β/2+A*L)*‖x-c‖^2 - (running P x V - running P c U) := by
  have he : ∀ᵐ ξ ∂dx g, (sourceField hp c+E₀+N₀) ξ = deriv P.f (c ξ) * D ξ := by
    filter_upwards [hE,sourceField_ae hp c,Lp.coeFn_add (sourceField hp c+E₀) N₀,
      Lp.coeFn_add (sourceField hp c) E₀] with ξ h₁ h₂ h₃ h₄
    rw [h₃,Pi.add_apply,h₄,Pi.add_apply,h₂,← h₁]
    ring
  have hq := (abs_le.mp (ht.pair hc hx hj hb hD he)).1
  rw [inner_add_left,inner_add_left] at hq
  have ho := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (observe_le (x-c)) 2)
    hp.beta_pos.le
  rw [inner_sub_right,inner_add_right,hn.symm_inner hg,inner_add_left,
    real_inner_comm (inject _ _) D,inject_inner,real_inner_comm _ (V-U)]
  linarith only [hq,ho,hp.running_change x c U V]

theorem Heat.variation (hz : Heat P T c v z) (hy : Heat P T x u y)
    (hp : Model P) (hs : 0 < s) (ht : s < T) :
    ∃ w l B J : Path g, Derivatives s T (z-y) w l ∧
      ∀ᵐ r ∂dt s T, Reaction P (z r) (B r) ∧ Reaction P (y r) (J r) ∧
        w r = inject hp.geometry (v r-u r) + l r - (B r-J r) := by
  obtain ⟨V,K,B,hd,_,he⟩ := hz.balance hp.geometry hs ht le_rfl
  obtain ⟨U,H₀,J,hv,_,hj⟩ := hy.balance hp.geometry hs ht le_rfl
  refine ⟨V-U,K-H₀,B,J,hd.sub hv,?_⟩
  filter_upwards [he,hj] with r h₁ h₂
  refine ⟨h₁.1,h₂.1,?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,map_sub,show inject hp.geometry (v r) = _ from h₁.2.symm,
    show inject hp.geometry (u r) = _ from h₂.2.symm]
  abel

end HeatSelection
