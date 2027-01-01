module

public import HeatProof.ComparisonWalls

/-!
# A solvable elliptic correction with two strict comparison signs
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
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}


theorem solve_range (hf : symp D.axisPair F = 0) : ∃ G, Graph D.ref G F := by
  let G := D.resolvent D.ref 0 F
  have hh := D.ok_ref.solve.mpr (show G = D.resolvent D.ref 0 F from rfl)
  rw [zero_smul,add_zero] at hh
  have he := D.ref_sym D.axis_graph hh
  rw [symp_sub,hf,symp_smul,← D.read_eq,D.read_axis,mul_one,symp_zero,
    zero_sub,neg_eq_zero] at he
  rw [he,zero_smul,sub_zero] at hh
  exact ⟨_,hh⟩

def signs (g : Geometry) : E g := (ones g,-ones g)

theorem signs_neg (D : Datum g) : symp D.axisPair (signs g) < 0 := by
  have hp : ∀ᵐ ξ ∂dx g, 0 < ones g ξ :=
    (ones_ae (g := g)).mono fun _ h => h.symm ▸ one_pos
  have ha := strict_inner (D.Y_pos.mono fun _ h => h.le) D.Y_ne hp
  have hb := strict_inner (D.P_pos.mono fun _ h => h.le) D.P_ne hp
  change ⟪D.Y,-ones g⟫_ℝ - ⟪D.P,ones g⟫_ℝ < 0
  rw [inner_neg_right]
  linarith only [ha,hb]

theorem second_correction (D : Datum g) :
    ∃ (c : ℝ) (G : E g), 0 < c ∧ Graph D.ref G (D.conjugate+c • signs g) ∧
      ByWall G.1 ∧ ByWall G.2 := by
  let c := (-D.inertia)/symp D.axisPair (signs g)
  have hc : 0 < c := div_pos_of_neg_of_neg (neg_neg_of_pos D.inertia_pos) D.signs_neg
  have hh : symp D.axisPair (D.conjugate+c • signs g) = 0 := by
    rw [symp_add,D.axis_conjugate,symp_smul,show c = _ from rfl,
      div_mul_cancel₀ _ D.signs_neg.ne,add_neg_cancel]
  obtain ⟨G,hG⟩ := solve_range hh
  have hp : Capped (ones g) := by
    refine ⟨1,one_pos,?_⟩
    filter_upwards [ones_ae (g := g)] with ξ he
    rw [he,abs_one]
  have hf := ref_cap D.conjugate_graph
  exact ⟨c,G,hc,hG,ref_wall hG (hf.1.add (hp.smul c)) (hf.2.add (hp.neg.smul c))⟩

def tilt (D : Datum g) (G : E g) (k : ℝ) :=
  D.axisPair+k • D.conjugate+k^2 • G

theorem tilt_graph (hG : Graph D.ref G (D.conjugate+c • signs g)) (k : ℝ) :
    Graph D.ref (D.tilt G k) (k • D.tilt G k+k^2 • (c • signs g-k • G)) := by
  convert (D.axis_graph.add (D.conjugate_graph.smul k)).add (hG.smul (k^2)) using 1
  · rfl
  simp only [tilt,smul_add,smul_sub,sq,mul_smul]
  abel

end Datum
end HeatSelection.Switch
