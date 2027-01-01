module

public import HeatProof.Interior

/-!
# Consequences of the full estimate for the state alone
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
variable {A μ : ℝ} {p₀ : Path g} {w : Representative g}

theorem layers_nonneg (hA : 0 ≤ A) (μ s T t : ℝ) : 0 ≤ layers A μ s T t :=
  mul_nonneg hA (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem boundedBy_sub (h : eLpNorm (fun ξ => x ξ - c ξ) ∞ (dx g) ≤ ENNReal.ofReal R)
    (hr : 0 ≤ R) : BoundedBy (x-c) R := by
  rw [eLpNorm_exponent_top (f := fun ξ => x ξ - c ξ)
    ((Lp.aestronglyMeasurable x).sub (Lp.aestronglyMeasurable c))] at h
  filter_upwards [Lp.coeFn_sub x c,
    ae_le_eLpNormEssSup (f := fun ξ => x ξ - c ξ) (μ := dx g)] with ξ hξ h₁
  rw [hξ,Pi.sub_apply,← Real.norm_eq_abs,← ENNReal.ofReal_le_ofReal_iff hr,ofReal_norm]
  exact h₁.trans h

theorem Residence.state (hy : Residence P c A μ s T y w p₀) (hA : 0 ≤ A)
    (ht : t ∈ Icc s T) : BoundedBy (y t-c) (layers A μ s T t) := by
  obtain ⟨_,_,_,h⟩ := hy
  exact boundedBy_sub ((le_add_right le_rfl).trans
    ((le_add_right le_rfl).trans (h t ht))) (layers_nonneg hA _ _ _ _)

theorem OneWell.exponential (h : OneWell P) : ExponentialDistance P := by
  intro R hR
  obtain ⟨A,μ,hA,hμ,h⟩ := h R hR
  refine ⟨A*(‖ones g‖+1),μ,by positivity,hμ,?_⟩
  intro T ht x hx u y hy r hr
  obtain ⟨c,hc,_,_,_,_,h⟩ := h T ht x hx u y hy
  refine (Metric.infDist_le_dist_of_mem hc).trans ?_
  rw [dist_eq_norm]
  refine (h.state hA.le hr).norm_le.trans ?_
  have hl := layers_nonneg hA.le μ 0 T r
  unfold layers at *
  linarith only [hl]

theorem small_layers (hA : 0 < A) (hμ : 0 < μ) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ {t T : ℝ}, L ≤ min t (T-t) → layers A μ 0 T t < η := by
  have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hμ)
  have h := (hl.add hl).const_mul A
  rw [add_zero,mul_zero] at h
  obtain ⟨L,hL,h₁⟩ := ((eventually_gt_atTop (0:ℝ)).and (h.eventually_lt_const hη)).exists
  refine ⟨L,hL,fun {t T} ht => lt_of_le_of_lt ?_ h₁⟩
  rw [layers,sub_zero,neg_mul,neg_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_min_iff.mp ht).1 hμ.le)))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_min_iff.mp ht).2 hμ.le)))) hA.le

theorem ExponentialDistance.interior (h : ExponentialDistance P) : InteriorDistance P := by
  intro R hR η hη
  obtain ⟨A,μ,hA,hμ,h⟩ := h R hR
  obtain ⟨L,hL,hl⟩ := small_layers hA hμ hη
  exact ⟨L,hL,fun T ht x hx u y hy r hr hm => (h T ht x hx u y hy r hr).trans_lt (hl hm)⟩

end HeatSelection
