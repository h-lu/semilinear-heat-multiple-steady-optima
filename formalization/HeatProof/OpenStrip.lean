module

public import HeatProof.ReferenceStrip

/-!
# Transfer of the uniform strip under bounded perturbations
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


theorem abs_symp (X Y : E g) : |symp X Y| ≤ 2*‖X‖*‖Y‖ := by
  rw [symp,two_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_fst_le X) (norm_snd_le Y) (norm_nonneg _) (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_snd_le X) (norm_fst_le Y) (norm_nonneg _) (norm_nonneg _))))

theorem EigenPair.scale {ν : ℝ} (h : EigenPair V r ν X Y) (d : ℝ) :
    EigenPair V r ν (d • X) (d • Y) := by
  rw [EigenPair,smul_comm r d,smul_comm ν d,smul_comm r d,smul_comm ν d,
    ← smul_sub,← smul_add]
  exact ⟨h.1.smul d,h.2.smul d⟩

theorem EigenPair.change {ν : ℝ} (h : EigenPair V r ν X Y) (A : Mat g) :
    Osc A ν X Y (r • X+(A-V) X) (r • Y+(A-V) Y) := by
  have he (X Y : E g) (hh : Graph V X Y) : Graph A X (Y+(A-V) X) := by
    rw [← graph_sub,sub_sub_cancel]
    exact hh
  rw [Osc,add_sub_right_comm,add_right_comm]
  exact ⟨he _ _ h.1,he _ _ h.2⟩

end Spectral
open Spectral

namespace Datum
variable (D : Datum g)

def width := D.strip_gap.choose/2

theorem width_pos : 0 < D.width := half_pos D.strip_gap.choose_spec.1

theorem clear_unit {V : Mat g} {F X Y : E g} {r ν : ℝ} (hv : dist V D.ref ≤ D.width)
    (hf : dist F D.conjugate ≤ D.width) (hr : |r| ≤ D.width)
    (he : EigenPair V r ν X Y) (hx : symp F X = 0) (hy : symp F Y = 0)
    (hn : ‖(X,Y)‖ = 1) : False := by
  rw [dist_comm,dist_eq_norm] at hv hf
  have hu (Z : E g) (hz : ‖Z‖ ≤ 1) : ‖r • Z+(D.ref-V) Z‖ ≤ D.strip_gap.choose := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    have h₁ := (mul_le_of_le_one_right (abs_nonneg r) hz).trans hr
    have h₂ := ((D.ref-V).le_opNorm Z).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hz).trans hv)
    unfold width at h₁ h₂
    linarith only [h₁,h₂]
  have ht (Z : E g) (hz : ‖Z‖ ≤ 1) (h : symp F Z = 0) :
      |symp D.conjugate Z| ≤ D.strip_gap.choose := by
    have hh := (abs_symp (D.conjugate-F) Z).trans (mul_le_of_le_one_right (by positivity) hz)
    rw [sub_symp,h,sub_zero] at hh
    unfold width at hf
    linarith only [hh,hf]
  have hX := (norm_fst_le _).trans_eq hn
  have hY := (norm_snd_le _).trans_eq hn
  exact D.strip_gap.choose_spec.2 (he.change D.ref) hn
    (max_le (hu _ hX) (hu _ hY)) (ht _ hX hx) (ht _ hY hy)

theorem clear {V : Mat g} {F : E g} {r : ℝ} (hv : dist V D.ref ≤ D.width)
    (hf : dist F D.conjugate ≤ D.width) (hr : |r| ≤ D.width) : Clear V F r := by
  intro ν X Y h hx hy
  by_cases ht : (X,Y) = 0
  · exact Prod.mk_eq_zero.mp ht
  let u := ‖(X,Y)‖⁻¹
  have hn : ‖u • (X,Y)‖ = 1 := by
    rw [norm_smul_of_nonneg (by unfold u; positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)
  exact (D.clear_unit hv hf hr (h.scale u) (by rw [symp_smul,hx,mul_zero])
    (by rw [symp_smul,hy,mul_zero]) hn).elim

end Datum
end HeatSelection.Switch
