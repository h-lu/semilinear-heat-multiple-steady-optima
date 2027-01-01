module

public import HeatProof.OscillationGraph

/-!
# Compactness and closedness of bounded phase oscillations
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


namespace Osc
variable {ν : ℝ} {f j : E g}

theorem compact_set (hg : Allowed g) (V : Mat g) :
    ∃ C : Set (ℝ × E g × E g), IsCompact C ∧
      ∀ ⦃ν : ℝ⦄ ⦃X Y f j : E g⦄, Osc V ν X Y f j →
        ‖(X,Y)‖ = 1 → ‖(f,j)‖ ≤ 1 → (ν,X,Y) ∈ C := by
  let B := 4*(1+‖V‖)
  obtain ⟨C,hC,h⟩ := (compact hg).image_closedBall_subset_compact (1+B+‖V‖)
  refine ⟨_,(isCompact_Icc (a := -B) (b := B)).prod (hC.prod hC),?_⟩
  intro ν X Y f j he hX hf
  have ht := he.unit hX hf
  have hx : ‖X‖ ≤ 1 := (norm_fst_le _).trans_eq hX
  have hy : ‖Y‖ ≤ 1 := (norm_snd_le _).trans_eq hX
  have hi (Z W : E g) (hz : ‖Z‖ ≤ 1) (hw : ‖W‖ ≤ 1+B) (hd : Graph V Z W) : Z ∈ C := by
    refine h ⟨_,mem_closedBall_zero_iff.mpr ?_,((graph_iff hg).mp hd).symm⟩
    exact (norm_sub_le _ _).trans (add_le_add hw
      ((V.le_opNorm Z).trans (mul_le_of_le_one_right (norm_nonneg _) hz)))
  have hs (Z : E g) (hz : ‖Z‖ ≤ 1) : ‖ν • Z‖ ≤ B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans ht
  exact ⟨abs_le.mp ht,
    hi X _ hx ((norm_sub_le _ _).trans (add_le_add ((norm_fst_le _).trans hf) (hs Y hy))) he.1,
    hi Y _ hy ((norm_add_le _ _).trans (add_le_add ((norm_snd_le _).trans hf) (hs X hx))) he.2⟩

theorem closed (hg : Allowed g) {N : ℕ → ℝ} {U W A B : ℕ → E g}
    (h : ∀ n, Osc V (N n) (U n) (W n) (A n) (B n))
    (ht : Tendsto N atTop (𝓝 ν)) (hx : Tendsto U atTop (𝓝 X))
    (hy : Tendsto W atTop (𝓝 Y)) (hf : Tendsto A atTop (𝓝 0))
    (hj : Tendsto B atTop (𝓝 0)) : EigenPair V 0 ν X Y := by
  have hu := (G hg).continuous.tendsto _
    |>.comp ((hf.sub (ht.smul hy)).sub ((V.continuous.tendsto _).comp hx))
  have hv := (G hg).continuous.tendsto _
    |>.comp ((hj.add (ht.smul hx)).sub ((V.continuous.tendsto _).comp hy))
  rw [EigenPair,zero_smul,zero_smul,graph_iff hg,graph_iff hg]
  exact ⟨tendsto_nhds_unique hx (hu.congr fun n => ((graph_iff hg).mp (h n).1).symm),
    tendsto_nhds_unique hy (hv.congr fun n => ((graph_iff hg).mp (h n).2).symm)⟩

end Osc
end Spectral
end HeatSelection.Switch
