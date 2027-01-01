module

public import HeatProof.EntireComparison

/-!
# Liouville rigidity inside the horizon and the lower trace at the exit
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
namespace Datum
variable (D : Datum g) {x y : H g} {s r t c a b : ℝ} {X : ℝ → E g} {R : Path g}


theorem reference_rhs (x : E g) : D.reference.rhs x =
    (inside D.hg x.2-x.1,x.2-D.feedback x.1) := by
  simp [Params.rhs_eq,reference,Params.load,feedback]

variable {D}

theorem opposite {S : Set ℝ} (h : D.reference.Motion S X) : D.reference.Motion S (-X) := by
  have he := h.arc.smul (-1)
  rw [neg_one_smul,neg_one_smul] at he
  apply he.congr (fun _ _ => rfl)
  intro t _
  simp only [Function.comp_apply,Pi.neg_apply,reference_rhs,Prod.fst_neg,Prod.snd_neg,
    map_neg,feedback_neg,Prod.neg_mk,neg_sub,neg_sub_neg]

theorem bounded_nonneg (h : D.reference.Motion univ X) (hc : ∀ r, ‖X r‖ ≤ c) :
    (∀ r, 0 ≤ (X r).1) ∧ (∀ r, 0 ≤ (X r).2) := by
  have hz : Reverse univ (0 : Path g) 0 := by
    simpa using! rest_reverse (S := univ) (x := (0:H g)) (y := 0)
      (by simpa using Dirichlet.zero g) 0
  exact nonnegative_entire h ⟨c,fun r _ => hc r⟩ hz (fun _ => le_rfl)
    ⟨c,fun r => by rw [sub_zero]; exact (norm_snd_le _).trans (hc r)⟩

theorem bounded_zero (h : D.reference.Motion univ X) (hc : ∀ r, ‖X r‖ ≤ c) : X = 0 := by
  have hh := bounded_nonneg h hc
  have hl := bounded_nonneg (opposite h) (c := c) (fun r => by simp [hc r])
  funext r
  exact Prod.ext (le_antisymm (neg_nonneg.mp (hl.1 r)) (hh.1 r))
    (le_antisymm (neg_nonneg.mp (hl.2 r)) (hh.2 r))

theorem signal_reverse (D : Datum g) (p : Mode g) : Reverse univ (p.signal D) 0 := by
  intro s t _ ht
  have hh := p.response (sub_nonneg.mpr ht) (Real.exp (p.rate*t)*p.height D)
  rw [mul_smul] at hh
  have he : backwards t (p.signal D) =
      fun r => Real.exp (-p.rate*r) • Real.exp (p.rate*t) • p.height D • p.φ := by
    funext r
    rw [backwards,Mode.signal,← mul_smul (Real.exp (-p.rate*r)),← Real.exp_add]
    ring_nf
  rw [he]
  exact hh

theorem signal_pos (D : Datum g) (p : Mode g) (r : ℝ) : 0 ≤ p.signal D r := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [Lp.coeFn_smul (Real.exp (p.rate*r)) (p.height D • p.φ),
    Lp.coeFn_smul (p.height D) p.φ,p.strict D.hg] with ξ ha hb hc
  rw [Mode.signal,ha,Pi.smul_apply,hb,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,smul_eq_mul]
  exact (mul_pos (Real.exp_pos _) (mul_pos (p.height_pos D) hc)).le

theorem Well.Arrival.nonneg {p : Mode g} (h : Well.Arrival p D X) :
    (∀ r, 0 ≤ (X r).1) ∧ (∀ r, p.signal D r ≤ (X r).2) :=
  nonnegative_entire h.1 h.2.1 (signal_reverse D p) (signal_pos D p) h.2.2

end Datum
end HeatSelection.Switch
