module

public import HeatProof.Defect

/-!
# Vanishing prefix defects and visits in every long window
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}
variable {V : ℕ → Input g} {Y : ℕ → Path g} {X : ℕ → H g} {Durs q : ℕ → ℝ}
variable {W : H g → ℝ} {δ : ℝ}

variable {K : Set (H g)} {η : ℝ} {p r l : ℕ → ℝ}

theorem ValueLimit.small_defect (hl : ValueLimit P W) (hp : Model P)
    (R : ℝ) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      ‖x‖ ≤ R → Optimal P T x u y → ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b+L ≤ T →
        defect P W u y a b ≤ δ := by
  obtain ⟨S,hS,hs⟩ := hp.optimal_bound R
  obtain ⟨L,hL⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp (hl S hS) (δ/2) (half_pos hδ))
  refine ⟨max 0 L,le_max_left _ _,?_⟩
  intro T x u y hx hy a b ha hab hb
  have hb' := (le_add_of_nonneg_right (le_max_left 0 L)).trans hb
  have ht : b ∈ Icc 0 T := ⟨ha.trans hab,hb'⟩
  refine (hy.1.defect_le hp hl ha hab le_rfl hb').trans
    ((hy.1.defect_prefix hp W ht).trans ?_)
  have h₁ : L ≤ T-b := by linarith only [le_max_right 0 L,hb]
  have h₂ := hs hx hy
  have h₃ := h₂ 0 (left_mem_Icc.mpr hy.1.1)
  rw [hy.1.2.2.2.1] at h₃
  have h₄ := hL _ (h₁.trans (sub_le_self _ ht.1)) _ (mem_closedBall_zero_iff.mpr h₃)
  have h₅ := hL _ h₁ _ (mem_closedBall_zero_iff.mpr (h₂ _ ht))
  rw [Real.dist_eq] at h₄ h₅
  linarith only [hy.cost_eq,(abs_lt.mp h₄).1,(abs_lt.mp h₄).2,
    (abs_lt.mp h₅).1,(abs_lt.mp h₅).2]

theorem Model.visit_window (hp : Model P) (R : ℝ) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      ‖x‖ ≤ R → Optimal P T x u y → ∀ a, 1 ≤ a → a+L ≤ T →
      ∃ r ∈ Icc a (a+L), ∃ c ∈ critical P, dist (y r) c < η := by
  by_contra! hn
  choose T X U Y hx hy a ha ht he using fun n : ℕ =>
    hn (n+1) (by positivity)
  let A (n : ℕ) := Icc (a n) (a n + (n+1))
  have hA : Tendsto (fun n => volume.real (A n)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    unfold A
    rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right (by positivity))]
    linarith
  obtain ⟨c,hc,σ,r,_,hr,h⟩ := hp.visit_limit (X := X) (V := U) (Durs := T)
    (Y := Y) (A := A) (E := 0) hx (fun n => (hy n).1)
    (fun n => sub_nonpos.mpr (hy n).cost_eq.le) (fun n => Icc_subset_Icc (ha _) (ht _)) hA
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp h η hη).exists
  exact (he _ _ (hr i) _ hc).not_gt hi

end HeatSelection
