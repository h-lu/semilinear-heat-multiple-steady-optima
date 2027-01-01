module

public import HeatProof.BoundedShift

/-!
# The real Hamiltonian graph with the signed Dirichlet diagonal
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

abbrev E (g : Geometry) := H g × H g
abbrev Mat (g : Geometry) := E g →L[ℝ] E g
abbrev CMat (g : Geometry) := Phase g →L[ℂ] Phase g

def Graph (V : Mat g) (X Y : E g) : Prop :=
  Dirichlet X.1 (Y.1-(V X).1) ∧ Dirichlet X.2 ((V X).2-Y.2)

def G (hg : Allowed g) : Mat g := (-poisson hg).prodMap (poisson hg)

theorem compact (hg : Allowed g) : IsCompactOperator (G hg) := by
  have h := poisson_compact hg
  let i := ContinuousLinearMap.inl ℝ (H g) (H g)
  let j := ContinuousLinearMap.inr ℝ (H g) (H g)
  let f := ContinuousLinearMap.fst ℝ (H g) (H g)
  let s := ContinuousLinearMap.snd ℝ (H g) (H g)
  have he : ⇑(G hg) = i ∘ (⇑(-poisson hg) ∘ f) + j ∘ (⇑(poisson hg) ∘ s) := by
    funext x
    apply Prod.ext <;> simp [i,j,f,s,G]
  rw [he]
  exact ((h.neg.comp_clm f).clm_comp i).add ((h.comp_clm s).clm_comp j)

variable {V A : Mat g} {X Y Z F : E g} {hg : Allowed g} {r t : ℝ}

theorem graph_iff (hg : Allowed g) : Graph V X Y ↔ X = G hg (Y-V X) := by
  rw [Prod.ext_iff]
  change _ ↔ X.1 = -poisson hg (Y.1-(V X).1) ∧ X.2 = poisson hg (Y.2-(V X).2)
  rw [← map_neg,eq_comm (a := X.1),eq_comm (a := X.2),poisson_iff,poisson_iff,neg_neg,neg_sub]
  rfl

theorem Graph.add (h : Graph V X Y) (k : Graph V Z F) : Graph V (X+Z) (Y+F) := by
  simp only [Graph,map_add,Prod.fst_add,Prod.snd_add,add_sub_add_comm]
  exact ⟨h.1.add k.1,h.2.add k.2⟩

theorem Graph.sub (h : Graph V X Y) (k : Graph V Z F) : Graph V (X-Z) (Y-F) := by
  unfold Graph
  rw [map_sub,Prod.fst_sub,Prod.fst_sub,Prod.fst_sub,Prod.snd_sub,Prod.snd_sub,Prod.snd_sub,
    sub_sub_sub_comm,sub_sub_sub_comm (V X).2]
  exact ⟨h.1.sub k.1,h.2.sub k.2⟩

theorem Graph.smul (h : Graph V X Y) (r : ℝ) : Graph V (r • X) (r • Y) := by
  simp only [Graph,map_smul,Prod.smul_fst,Prod.smul_snd,← smul_sub]
  exact ⟨h.1.smul r,h.2.smul r⟩

theorem Graph.unique (h : Graph V X Y) (k : Graph V X F) : Y = F :=
  Prod.ext (sub_left_inj.mp (h.1.unique k.1)) (sub_right_inj.mp (h.2.unique k.2))

theorem graph_add : Graph (V+A) X Y ↔ Graph V X (Y-A X) := by
  simp only [Graph,add_apply,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  rw [sub_add_eq_sub_sub,sub_right_comm,sub_sub_eq_add_sub]

theorem graph_sub : Graph (V-A) X Y ↔ Graph V X (Y+A X) := by
  rw [sub_eq_add_neg,graph_add,neg_apply,sub_neg_eq_add]

theorem graph_shift : Graph (V-r • (1 : Mat g)) X Y ↔ Graph V X (Y+r • X) := by
  rw [graph_sub,smul_apply,one_apply_eq_self]

end Spectral
end HeatSelection.Switch
