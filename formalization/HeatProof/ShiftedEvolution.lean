module

public import HeatProof.MotionResponses

/-!
The exact adjoint source after subtraction of the common static price
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum.Well
variable {D : Datum g} (w : D.Well) {T R s t : ℝ} {x : H g} {y p : Path g} {u : Input g}


abbrev task := D.task w.ε w.β
def terminal := basePrice D.test w.ε w.l

def optPath (y p : Path g) (t : ℝ) : E g := (y t,w.terminal-p t)

theorem input_eq {v : U g} {x : H g} (h : v = -cut (du_le_dx D.hg) x) :
    cut (du_le_dx D.hg) (w.terminal - x) = v := by
  rw [terminal,map_sub,base_input D.test D.hg,zero_sub,h]

theorem terminal_eq :
    ∃ l, Dirichlet w.terminal l ∧ ∀ a p v k : H g,
      (∀ᵐ ξ ∂dx g, -v ξ - k ξ + deriv w.task.f (a ξ) * p ξ = source w.task a ξ) →
      v = (l-k) - (w.params.rhs (a,w.terminal-p)).2 := by
  obtain ⟨l,hd,he⟩ := base_adjoint D.test w.ep w.bp w.l
  refine ⟨l,hd,?_⟩
  intro a p v k hp
  let u := w.terminal-p
  change v = l-k-(w.params.rhs (a,u)).2
  rw [w.params.rhs_eq]
  change v = l-k-(u-w.params.load (a,u))
  apply Lp.ext
  filter_upwards [hp,he,Lp.coeFn_sub (l-k) (u-w.params.load (a,u)),Lp.coeFn_sub l k,
    Lp.coeFn_sub u (w.params.load (a,u)),w.params.load_ae (a,u),
    Lp.coeFn_sub w.terminal p,base_ae D.test w.ε w.l,Lp.coeFn_zero ℝ 2 (dx g)]
    with ξ hp he h₁ h₂ h₃ hl h₄ h₅ h₀
  have ha : u ξ = w.l/w.ε*D.N ξ - p ξ := by
    rw [show u = w.terminal-p from rfl,h₄,Pi.sub_apply,terminal,h₅]
  rw [h₁,Pi.sub_apply,h₂,h₃,Pi.sub_apply,Pi.sub_apply,hl]
  simp only [params,ha]
  rw [reaction_deriv,h₀,Pi.zero_apply,slope_zero,h₅,source] at he
  change -v ξ - k ξ + deriv (family g D.N w.ε w.β w.l).f (a ξ)*p ξ =
    source (family g D.N w.ε w.β w.l) a ξ at hp
  rw [reaction_deriv,source] at hp
  have hh : w.ε*slope (a ξ)*(w.l/w.ε*D.N ξ) = w.l*D.N ξ*slope (a ξ) := by
    have hε := w.ep
    field_simp
  by_cases hi : ξ ∈ exterior g
  · rw [indicator_of_mem hi,HeatSelection.residual,h₀,Pi.zero_apply] at he
    rw [indicator_of_mem hi,HeatSelection.residual] at hp
    rw [indicator_of_mem hi]
    simp only [family] at he hp
    linarith only [he,hp,hh]
  rw [indicator_of_notMem hi] at he hp ⊢
  linarith only [he,hp,hh]

end Datum.Well
end HeatSelection.Switch
