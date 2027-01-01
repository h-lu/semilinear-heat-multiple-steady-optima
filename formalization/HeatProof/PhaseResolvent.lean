module

public import HeatProof.PhaseComplex

/-!
# Resolvent on the complexified signed Dirichlet graph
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

variable {V A : Mat g} {X Y Z F : E g} {hg : Allowed g} {r t : ℝ}


def Shifted (V : Mat g) (s : ℂ) (x y : Phase g) : Prop :=
  Graph V (realPart x) (realPart (y+s • x)) ∧
  Graph V (imagPart x) (imagPart (y+s • x))

variable {x y : Phase g} {s : ℂ}

theorem shifted_iff (hg : Allowed g) :
    Shifted V s x y ↔ x = cx (G hg) (y-(cx V-s • (1 : CMat g)) x) := by
  have he : y-(cx V-s • (1 : CMat g)) x = y+s • x-cx V x := by
    rw [sub_apply,smul_apply,one_apply_eq_self]; abel
  rw [he,Shifted,graph_iff hg,graph_iff hg]
  have eq (z : Phase g) : x = z ↔ realPart x = realPart z ∧ imagPart x = imagPart z :=
    ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,fun h => ext h.1 h.2⟩
  rw [eq]
  simp only [real_cx,imag_cx,map_sub]

theorem shifted_regular_of_kernel (hg : Allowed g)
    (hi : ∀ x, Shifted V s x 0 → x = 0) :
    ∃ R : CMat g, ∀ x y, Shifted V s x y ↔ x = R y := by
  have hu := invert (V := cx V-s • (1 : CMat g)) (cx_compact_of (compact hg))
    (fun x h => hi x ((shifted_iff hg).mpr h))
  exact ⟨_,fun _ _ => (shifted_iff hg).trans (solve_iff hu _ _)⟩

def EigenPair (V : Mat g) (σ ν : ℝ) (X Y : E g) : Prop :=
  Graph V X (σ • X-ν • Y) ∧ Graph V Y (σ • Y+ν • X)

theorem kernel_iff : Shifted V s x 0 ↔
    EigenPair V s.re s.im (realPart x) (imagPart x) := by
  simp only [Shifted,zero_add,real_smul,imag_smul,EigenPair]

theorem shifted_real_iff :
    Shifted V (r:ℂ) x y ↔ Graph (V-r • 1) (realPart x) (realPart y) ∧
      Graph (V-r • 1) (imagPart x) (imagPart y) := by
  simp only [Shifted,map_add,real_smul,imag_smul,Complex.ofReal_re,Complex.ofReal_im,
    zero_smul,sub_zero,add_zero,graph_shift]

theorem shifted_dirichlet :
    Shifted V s x y ↔
      Dirichlet x.1 ((y+s • x).1-(cx V x).1) ∧
      Dirichlet x.2 ((cx V x).2-(y+s • x).2) := by
  let z := y+s • x
  have hd (a b : HC g) : Dirichlet a b ↔
      Dirichlet (reField a) (reField b) ∧ Dirichlet (imField a) (imField b) := by
    refine ⟨fun h => ⟨h.re,h.im⟩, fun h => ?_⟩
    simpa only [combine_parts] using h.1.combine h.2
  rw [hd,hd]
  change (Graph V (realPart x) (realPart z) ∧ Graph V (imagPart x) (imagPart z)) ↔ _
  rw [and_and_and_comm]
  simp only [Graph,map_sub]
  simp only [cx,ContinuousLinearMap.coe_mk',LinearMap.coe_mk,AddHom.coe_mk,
    pack,combine_re,combine_im]
  rfl

end Spectral
end HeatSelection.Switch
