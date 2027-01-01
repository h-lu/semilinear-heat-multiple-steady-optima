module

public import HeatProof.WellLag

/-!
# Restoring the original two endpoints and the continuous control representative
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

def Tracks (hp : Model P) (S : ℝ) (a : H g) (η : ℝ) :=
  ∀ L : ℝ, 0 < L → ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧
    ∀ ⦃T : ℝ⦄ ⦃x : H g⦄ ⦃u : Input g⦄ ⦃y p : Path g⦄, System hp T x u y p S →
      (∀ t ∈ Icc L (T-L), dist (y t) a < η) → AtWell P T u y a K μ

theorem Tracks.mono (ht : Tracks hp S a η) (hδ : δ ≤ η) : Tracks hp S a δ := by
  intro L hL
  obtain ⟨K,μ,hK,hμ,h⟩ := ht L hL
  refine ⟨K,μ,hK,hμ,?_⟩
  intro T x u y p hy hh
  exact h hy (fun t h' => (hh t h').trans_le hδ)

theorem shell_shift (μ s T t : ℝ) :
    shell μ s (T-s) t = Real.exp (μ*s)*shell μ 0 T t := by
  rw [shell,shell,mul_add,← Real.exp_add,← Real.exp_add]
  congr 2 <;> ring

theorem Triple.tracks (ht : Triple P a c b) (hp : Model P)
    (hf : StrictFrequency P a) (hS : 0 ≤ S) : ∃ η : ℝ, 0 < η ∧ Tracks hp S a η := by
  obtain ⟨δ,K,μ,hδ,hK,hμ,h₁⟩ := ht.decay hp hf hS
  obtain ⟨η,hη,h₂⟩ := ht.near hp hS hδ
  obtain ⟨B,hB,ha,hb⟩ := ht.bound hp
  refine ⟨η,hη,fun L hL => ?_⟩
  let D := L+1
  let A := max K (S+B) * Real.exp (μ*D)
  have hA : 0 < A := mul_pos (lt_of_lt_of_le hK (le_max_left _ _)) (Real.exp_pos _)
  refine ⟨3*A,μ,by positivity,hμ,?_⟩
  intro T x u y p hy hh
  obtain ⟨w,hw⟩ := hy.represent
  refine ⟨p,w,hy.adj,hw,hw.residence hp.geometry ht hA.le ?_⟩
  intro t ht'
  by_cases h : D < t ∧ t < T-D
  · have h₃ : D < T-D := h.1.trans h.2
    have hd : L < D := lt_add_one _
    have h₄ : T-D ≤ T := sub_le_self _ (hL.trans hd).le
    have h₅ := Icc_subset_Icc hL.le h₄
    have h₆ := Icc_subset_Icc (hL.trans hd).le h₄
    have h₇ := h₂ (hy.motion hL (hd.trans h₃) h₄)
      (fun _ hr => hy.stateBound _ (h₅ hr)) (fun _ hr => hy.adjBound _ (h₅ hr))
      (fun _ hr => hh _ (Icc_subset_Icc le_rfl (sub_le_sub_left hd.le T) hr))
    obtain ⟨h₈,h₉⟩ := h₁ (hy.motion (hL.trans hd) h₃ h₄) (fun _ hr => hy.stateBound _ (h₆ hr))
      (fun _ hr => hy.adjBound _ (h₆ hr)) h₇ t ⟨h.1.le,h.2.le⟩
    have hle : layers K μ D (T-D) t ≤ layers A μ 0 T t := by
      change K * shell μ D (T-D) t ≤ A * shell μ 0 T t
      rw [shell_shift,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (shell_pos _ _ _ _).le
    exact ⟨h₈.mono hle,h₉.mono hle⟩
  have he : t-0 ≤ D ∨ T-t ≤ D := by by_contra! h';exact h ⟨by linarith [h'.1],by linarith [h'.2]⟩
  have hl : S+B ≤ layers A μ 0 T t := by
    change S+B ≤ (max K (S+B) * Real.exp (μ*D))*shell μ 0 T t
    rw [mul_assoc]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right
      (le_trans (add_nonneg hS hB) (le_max_right _ _)) (shell_edge hμ he))
  exact ⟨((hy.stateBound _ ht').sub ha).mono hl,((hy.adjBound _ ht').sub hb).mono hl⟩

end HeatSelection
