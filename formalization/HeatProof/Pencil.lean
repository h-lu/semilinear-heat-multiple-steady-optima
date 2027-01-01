module

public import HeatProof.MomentGraph

/-!
# Real equations for the linearized state and adjoint on a vertical line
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

/-- The extension followed by restriction in the feedback term BB*. -/
def feedbackMap (hg : Allowed g) : H g →L[ℝ] H g :=
  (inject hg).toContinuousLinearMap.comp (cut (du_le_dx hg))

theorem feedbackMap_apply (hg : Allowed g) (x : H g) :
    feedbackMap hg x = inject hg (cut (du_le_dx hg) x) := rfl

theorem feedbackMap_bound (hg : Allowed g) (x : H g) : ‖feedbackMap hg x‖ ≤ ‖x‖ := by
  rw [feedbackMap_apply,LinearIsometry.norm_map]
  exact norm_cut_le _ _

/-- Two real pairs, giving the two complex spatial amplitudes. -/
abbrev Modes (g : Geometry) := (H g × H g) × (H g × H g)

def diagonal (D : Linearized P a p) (ν : ℝ) (G X : Modes g) :=
  Harmonic D ν G.1.1 G.1.2 X.1.1 X.1.2 ∧ Harmonic D (-ν) G.2.1 G.2.2 X.2.1 X.2.2

def coupling (hg : Allowed g) (D : Linearized P a p) (σ : ℝ) (X : Modes g) : Modes g :=
  ((σ • X.1.1 + feedbackMap hg X.2.1, σ • X.1.2 + feedbackMap hg X.2.2),
   (-σ • X.2.1 - D.M X.1.1, -σ • X.2.2 - D.M X.1.2))

def Pencil (hg : Allowed g) (D : Linearized P a p) (σ ν : ℝ) (F X : Modes g) :=
  diagonal D ν (F - coupling hg D σ X) X

def RegularLine (hg : Allowed g) (D : Linearized P a p) (σ : ℝ) :=
  ∀ ⦃ν : ℝ⦄ ⦃X : Modes g⦄, Pencil hg D σ ν 0 X → X = 0

theorem coupling_cont (hg : Allowed g) (D : Linearized P a p) (σ : ℝ) :
    Continuous (coupling hg D σ) := by unfold coupling;fun_prop

theorem coupling_smul (hg : Allowed g) (D : Linearized P a p) (σ c : ℝ) (X : Modes g) :
    coupling hg D σ (c • X) = c • coupling hg D σ X := by
  simp only [coupling,Prod.smul_fst,Prod.smul_snd,smul_comm _ c,map_smul]
  simp [smul_add,smul_sub]

theorem Harmonic.smul (h : Harmonic D ν f j x y) (c : ℝ) :
    Harmonic D ν (c • f) (c • j) (c • x) (c • y) := by
  unfold Harmonic
  rw [map_smul,map_smul,smul_comm ν c,smul_comm ν c,← smul_sub,← smul_sub,← smul_add,
    ← smul_sub]
  exact ⟨h.1.smul c,h.2.smul c⟩

theorem Pencil.smul {F X : Modes g} (h : Pencil hg D σ ν F X) (c : ℝ) :
    Pencil hg D σ ν (c • F) (c • X) := by
  rw [Pencil,coupling_smul,← smul_sub]
  exact ⟨h.1.smul c,h.2.smul c⟩

end HeatSelection
