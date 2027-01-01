module

public import HeatProof.LogarithmicWindow

/-!
# Quantitative drift bounds on finite time windows for a bounded variation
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
variable {D : Datum g} {K T L U C R M a b s t r z l : ℝ} {w : D.Well}
    {X Y F : ℝ → E g} {S I : Set ℝ}

namespace Current
variable (j : Current D K)

variable (h : Variation D K ε S X F)
include h


theorem mild (hi : Icc s t ⊆ S) (ht : s ≤ t) (hm : ∀ r ∈ Icc s t, ‖X r‖ ≤ M) :
    j.B (X s) ≤ j.B (X t)+j.C*ε*M^2*(t-s) := by
  have he := (h.sector _ (hi (left_mem_Icc.mpr ht))).pos
  have h₁ (r) (hr : r ∈ Icc s t) : -(j.C*ε*M^2) ≤ ‖D.transverse (X r)‖^2-j.C*ε*‖X r‖^2 := by
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hm r hr) 2)
      (mul_nonneg j.pos.le he.le)
    linarith only [h₂,sq_nonneg ‖D.transverse (X r)‖]
  linarith only [j.increase h hi ht h₁]

theorem average (hi : Icc s t ⊆ S) (ht : s ≤ t) (hm : ∀ r ∈ Icc s t, ‖X r‖ ≤ M) :
    ∃ r ∈ Icc s t, ‖D.transverse (X r)‖^2*(t-s) ≤
      j.B (X t)-j.B (X s)+j.C*ε*M^2*(t-s) := by
  obtain ⟨r,hr,hd⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
    ((D.transverse.continuous.comp_continuousOn (h.cont.mono hi)).norm.pow 2)
  have he := (h.sector _ (hi hr)).pos
  have h₁ := j.increase h hi ht (l := ‖D.transverse (X r)‖^2-j.C*ε*M^2)
    (fun _ ht' => sub_le_sub (hd ht') (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hm _ ht') 2) (mul_nonneg j.pos.le he.le)))
  exact ⟨r,hr,by linarith only [h₁]⟩

omit h in
theorem bound {x : E g} (hx : ‖x‖ ≤ M) : |j.B x| ≤ ‖j.form‖*M^2 :=
  (form_quad _ x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (norm_nonneg j.form))

omit h in
def spanLength (M δ : ℝ) := (2*‖j.form‖*M^2+δ) / (δ/(j.C*M+1))^2

omit h in
theorem span_pos (hm : 0 ≤ M) {δ : ℝ} (hd : 0 < δ) : 0 < j.spanLength M δ := by
  have hc := j.pos
  unfold spanLength
  positivity

theorem ends (hi : Icc s t ⊆ S) (hm : ∀ r ∈ Icc s t, ‖X r‖ ≤ M)
    (hn : 0 ≤ M) {δ : ℝ} (hd : 0 < δ)
    (hl : j.spanLength M δ ≤ t-s) (he : j.C*ε*M^2*(t-s) ≤ δ) :
    j.B (X s) ≤ 2*δ ∧ -(2*δ) ≤ j.B (X t) := by
  have ht := sub_nonneg.mp ((j.span_pos hn hd).le.trans hl)
  have hε := (h.sector _ (hi (left_mem_Icc.mpr ht))).pos
  obtain ⟨r,hr,hh⟩ := j.average h hi ht hm
  have hc := j.pos
  have hp : 0 < δ/(j.C*M+1) := by positivity
  have h₁ : ‖D.transverse (X r)‖^2*(t-s) ≤ 2*‖j.form‖*M^2+δ := by
    linarith only [hh,he,(abs_le.mp (j.bound (hm _ (left_mem_Icc.mpr ht)))).1,
      (abs_le.mp (j.bound (hm _ (right_mem_Icc.mpr ht)))).2]
  have h₂ : ‖D.transverse (X r)‖ ≤ δ/(j.C*M+1) := by
    have h₃ := (div_le_iff₀' (sq_pos_of_pos hp)).mp hl
    exact le_of_sq_le_sq ((mul_le_mul_iff_left₀ ((j.span_pos hn hd).trans_le hl)).mp
      (h₁.trans h₃)) hp.le
  have h₄ : |j.B (X r)| ≤ δ := by
    apply (j.size _).trans
    exact (mul_le_mul_of_nonneg_right (le_trans
      (mul_le_mul_of_nonneg_left (hm _ hr) hc.le) (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _)).trans ((le_div_iff₀' (by positivity)).mp h₂)
  have h₅ := j.mild h ((Icc_subset_Icc_right hr.2).trans hi) hr.1
    (fun _ h' => hm _ (Icc_subset_Icc_right hr.2 h'))
  have h₆ := j.mild h ((Icc_subset_Icc_left hr.1).trans hi) hr.2
    (fun _ h' => hm _ (Icc_subset_Icc_left hr.1 h'))
  have h₇ : 0 ≤ j.C*ε*M^2 := by positivity
  constructor
  · linarith only [h₅,he,(abs_le.mp h₄).2,
      mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 s) h₇]
  linarith only [h₆,he,(abs_le.mp h₄).1,
    mul_le_mul_of_nonneg_left (sub_le_sub_left hr.1 t) h₇]

end Current

end Datum
end HeatSelection.Switch
