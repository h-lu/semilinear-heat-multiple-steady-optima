module

public import HeatProof.StrictAtBoth
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Inverting the shifted graph via the compact Dirichlet inverse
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

variable {𝕜 F : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {G V : F →L[𝕜] F}

def solve (G V : F →L[𝕜] F) := Ring.inverse (1+G*V)*G

theorem invert (hg : IsCompactOperator G) (hi : ∀ x, x = G (0-V x) → x = 0) :
    IsUnit (1+G*V) := by
  have hh : IsCompactOperator (-(G*V)) := (hg.comp_clm V).neg
  have hu := (hh.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:𝕜) ≠ 0)).resolve_left
    (by
      intro he
      obtain ⟨x,hx⟩ := he.exists_hasEigenvector
      have he' : (-(G*V)) x = (1:𝕜) • x := hx.apply_eq_smul
      rw [one_smul] at he'
      exact hx.2 (hi x (by rw [zero_sub,map_neg]; exact he'.symm)))
  change IsUnit (algebraMap 𝕜 _ 1 - (-(G*V))) at hu
  rwa [map_one,sub_neg_eq_add] at hu

omit [CompleteSpace F] in
theorem solve_iff (hu : IsUnit (1+G*V)) (x y : F) :
    x = G (y-V x) ↔ x = solve G V y := by
  rw [map_sub,eq_sub_iff_add_eq]
  let A := 1+G*V
  change A x = G y ↔ x = Ring.inverse A (G y)
  constructor
  · intro he
    rw [← he,← mul_apply_eq_comp,Ring.inverse_mul_cancel _ hu,one_apply_eq_self]
  intro he
  rw [he,← mul_apply_eq_comp,Ring.mul_inverse_cancel _ hu,one_apply_eq_self]

theorem inverse_cont (hu : IsUnit (1+G*V)) : ContinuousAt (solve G) V := by
  have hc : Continuous (fun M : F →L[𝕜] F => 1+G*M) := by fun_prop
  obtain ⟨u,he⟩ := hu
  have hi := NormedRing.inverse_continuousAt u
  rw [he] at hi
  exact (hi.comp (f := fun M => 1+G*M) hc.continuousAt).mul continuousAt_const

theorem invert_open (G : F →L[𝕜] F) : IsOpen {V : F →L[𝕜] F | IsUnit (1+G*V)} :=
  Units.isOpen.preimage (show Continuous (fun M : F →L[𝕜] F => 1+G*M) by fun_prop)

end Spectral
end HeatSelection.Switch
