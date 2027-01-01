module

public import HeatProof.PartResidence

/-!
# Exponential residence on each part of a single optimality system
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T r μ η C δ R S K B L : ℝ}
    {y z p v q h l : Path g} {u : Input g} {w : Representative g} {c : U g}
    {D : Linearized P a b} {hp : Model P}


def TubeOn (hp : Model P) (S : ℝ) (a : H g) (η : ℝ) :=
  ∀ L : ℝ, 0 < L → ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧
    ∀ ⦃T s r : ℝ⦄ ⦃x : H g⦄ ⦃u : Input g⦄ ⦃y p : Path g⦄ ⦃w : Representative g⦄,
      System hp T x u y p S → Represents T u p w → 0 ≤ s → r ≤ T →
      (∀ t ∈ Icc (s+L) (r-L), dist (y t) a < η) → Residence P a K μ s r y w p

theorem Triple.tube (ht : Triple P a c b) (hp : Model P)
    (hf : StrictFrequency P a) (hS : 0 ≤ S) : ∃ η : ℝ, 0 < η ∧ TubeOn hp S a η := by
  obtain ⟨δ,K,μ,hδ,hK,hμ,h₁⟩ := ht.decay hp hf hS
  obtain ⟨η,hη,h₂⟩ := ht.near hp hS hδ
  obtain ⟨B,hB,ha,hb⟩ := ht.bound hp
  refine ⟨η,hη,fun L hL => ?_⟩
  let D := L+1
  let A := max K (S+B) * Real.exp (μ*D)
  have hA : 0 < A := mul_pos (lt_of_lt_of_le hK (le_max_left _ _)) (Real.exp_pos _)
  refine ⟨3*A,μ,by positivity,hμ,?_⟩
  intro T s r x u y p w hy hw hs hr hh
  refine hw.part_residence hp.geometry ht hA.le hs hr ?_
  intro t ht'
  by_cases h : s+D < t ∧ t < r-D
  · have h₃ := h.1.trans h.2
    have hd : L < D := lt_add_one _
    have h₄ := (sub_le_self r (hL.trans hd).le).trans hr
    have h₅ := Icc_subset_Icc (add_pos_of_nonneg_of_pos hs hL).le h₄
    have h₆ := Icc_subset_Icc (add_pos_of_nonneg_of_pos hs (hL.trans hd)).le h₄
    have h₇ := h₂ (hy.motion (add_pos_of_nonneg_of_pos hs hL)
      ((add_lt_add_right hd s).trans h₃) h₄)
      (fun _ ht => hy.stateBound _ (h₅ ht)) (fun _ ht => hy.adjBound _ (h₅ ht))
      (fun _ ht => hh _ (Icc_subset_Icc le_rfl (sub_le_sub_left hd.le r) ht))
    rw [add_assoc] at h₇
    obtain ⟨h₈,h₉⟩ := h₁ (hy.motion (add_pos_of_nonneg_of_pos hs (hL.trans hd)) h₃ h₄)
      (fun _ ht => hy.stateBound _ (h₆ ht)) (fun _ ht => hy.adjBound _ (h₆ ht))
      h₇ t ⟨h.1.le,h.2.le⟩
    have hle : layers K μ (s+D) (r-D) t ≤ layers A μ s r t := by
      change K * shell μ (s+D) (r-D) t ≤ A * shell μ s r t
      rw [shell_inset,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (shell_pos _ _ _ _).le
    exact ⟨h₈.mono hle,h₉.mono hle⟩
  have he : t-s ≤ D ∨ r-t ≤ D := by by_contra! h';exact h ⟨by linarith [h'.1],by linarith [h'.2]⟩
  have hl : S+B ≤ layers A μ s r t := by
    change S+B ≤ (max K (S+B) * Real.exp (μ*D))*shell μ s r t
    rw [mul_assoc]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right
      (le_trans (add_nonneg hS hB) (le_max_right _ _)) (shell_edge hμ he))
  have ht₀ := Icc_subset_Icc hs hr ht'
  exact ⟨((hy.stateBound _ ht₀).sub ha).mono hl,((hy.adjBound _ ht₀).sub hb).mono hl⟩

end HeatSelection
