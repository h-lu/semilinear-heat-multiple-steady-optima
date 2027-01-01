module

public import HeatProof.HarmonicEnergy

/-!
# The strict frequency test in real coordinates
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}
variable {ν σ : ℝ} {i k z w : H g}
variable {D : Linearized P a p} {hg : Allowed g} {hp : Model P}

/-- Same gap over all frequencies, written in the two real quadratures. -/
def FrequencyLower (hg : Allowed g) (D : Linearized P a p) (c : ℝ) :=
  ∀ ⦃ν : ℝ⦄ ⦃u v : U g⦄ ⦃x y : H g⦄,
    Harmonic D ν (inject hg u) (inject hg v) x y →
    c*(‖u‖^2+‖v‖^2) ≤ ‖u‖^2+‖v‖^2 + (⟪x,D.M x⟫_ℝ + ⟪y,D.M y⟫_ℝ)

theorem frequency_iff (D : Linearized P a p) (hp : Model P)
    (ha : BoundedBy a R) (had : SteadyAdjoint P a p) :
    StrictFrequency P a ↔ ∃ c, 0 < c ∧ FrequencyLower hp.geometry D c := by
  constructor
  · rintro ⟨p',hp',c,hc,h⟩
    have he : p' = p := (ha.steady_adjoint hp).unique hp' had
    subst p'
    refine ⟨c,hc,?_⟩
    intro ν u v x y hxy
    obtain ⟨X,_,hu,_,hl⟩ := h ν (combine u v)
    rw [← hu _ ((harmonic_iff D hp.geometry).mp hxy),combine_norm,(D.weight.energy x y).2] at hl
    exact hl
  rintro ⟨c,hc,h⟩
  refine ⟨p,had,c,hc,fun ν U₀ => ?_⟩
  obtain ⟨x,y,hxy⟩ := D.harmonic_solve hp ha ν
    (inject hp.geometry (reField U₀)) (inject hp.geometry (imField U₀))
  have hx := (harmonic_iff D hp.geometry).mp hxy
  rw [combine_parts] at hx
  refine ⟨combine x y,hx,fun _ hz => resolvent_unique hp D hz hx,(D.weight.energy x y).1,?_⟩
  rw [← combine_parts U₀,combine_norm,(D.weight.energy x y).2]
  exact h hxy

theorem Triple.freq_iff (ht : Triple P a u p) (D : Linearized P a p) (hp : Model P) :
    StrictFrequency P a ↔ ∃ c, 0 < c ∧ FrequencyLower hp.geometry D c :=
  frequency_iff D hp (ht.1.1.bound hp le_rfl) ht.2.1

theorem Triple.feedback (ht : Triple P a u p) (hp : Model P) :
    u = -cut (du_le_dx hp.geometry) p := steady_stationary hp ht.1 ht.2.1

end HeatSelection
