module

public import HeatProof.VariationCollar

/-!
# Positive differential identities for the two real harmonic components
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {X Y V W S D J Q : ℝ → ℝ}

structure Oscillation (l ν : ℝ) (Q X Y V W : ℝ → ℝ) : Prop where
  real : Equation 0 l X V (fun t => Q t*X t - ν*Y t)
  imag : Equation 0 l Y W (fun t => Q t*Y t + ν*X t)
  left : X 0 = 0
  right : Y 0 = 0
  positive : ∀ t ∈ Icc 0 l, 0 ≤ Q t

structure ModulusSystem (l ν : ℝ) (Q u S D J : ℝ → ℝ) : Prop where
  amp : Primitive 0 l u (fun t => 2*S t)
  slope : Primitive 0 l S (fun t => D t+Q t*u t)
  speed : Primitive 0 l D (fun t => 2*(Q t*S t+J t))
  area : Primitive 0 l J (fun t => ν^2*u t)
  zero : u 0 = 0
  flat : S 0 = 0
  start : J 0 = 0
  norm : ∀ t ∈ Icc 0 l, 0 ≤ u t
  sq : ∀ t ∈ Icc 0 l, 0 ≤ D t
  positive : ∀ t ∈ Icc 0 l, 0 ≤ Q t

theorem Oscillation.system (he : Oscillation l ν Q X Y V W) (hl : 0 ≤ l) :
    ModulusSystem l ν Q (fun t => X t*X t+Y t*Y t)
      (fun t => X t*V t+Y t*W t) (fun t => V t*V t+W t*W t)
      (fun t => ν*(X t*W t-Y t*V t)) := by
  obtain ⟨⟨hx,hv⟩,⟨hy,hw⟩,h₀,h₁,hq⟩ := he
  refine ⟨((hx.prod hx hl).add (hy.prod hy hl)).congr ?_,
    ((hx.prod hv hl).add (hy.prod hw hl)).congr ?_,
    ((hv.prod hv hl).add (hw.prod hw hl)).congr ?_,
    (((hx.prod hw hl).sub (hy.prod hv hl)).const_mul ν).congr ?_,
    by simp [h₀,h₁],by simp [h₀,h₁],by simp [h₀,h₁],
    fun t _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _),
    fun t _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _),hq⟩ <;>
    apply Eventually.of_forall <;> intro t <;> simp only [Pi.sub_apply] <;> ring

theorem ModulusSystem.restrict (he : ModulusSystem l ν Q u S D J) (hd : d ≤ l) :
    ModulusSystem d ν Q u S D J :=
  ⟨he.amp.restrict le_rfl hd,he.slope.restrict le_rfl hd,he.speed.restrict le_rfl hd,
    he.area.restrict le_rfl hd,he.zero,he.flat,he.start,
    fun t h => he.norm t (Icc_subset_Icc_right hd h),
    fun t h => he.sq t (Icc_subset_Icc_right hd h),
    fun t h => he.positive t (Icc_subset_Icc_right hd h)⟩

theorem ModulusSystem.scale (he : ModulusSystem l ν Q u S D J) (hk : 0 ≤ k) :
    ModulusSystem l ν Q (fun t => k*u t) (fun t => k*S t)
      (fun t => k*D t) (fun t => k*J t) := by
  refine ⟨(he.amp.const_mul k).congr ?_,(he.slope.const_mul k).congr ?_,
    (he.speed.const_mul k).congr ?_,(he.area.const_mul k).congr ?_,by rw [he.zero,mul_zero],
    by rw [he.flat,mul_zero],by rw [he.start,mul_zero],
    fun t h => mul_nonneg hk (he.norm t h),fun t h => mul_nonneg hk (he.sq t h),he.positive⟩ <;>
    apply Eventually.of_forall <;> intro t <;> ring

theorem ModulusSystem.order (he : ModulusSystem l ν Q u S D J) (hl : 0 ≤ l) :
    MonotoneOn u (Icc 0 l) ∧ MonotoneOn S (Icc 0 l) ∧ MonotoneOn D (Icc 0 l) ∧
    MonotoneOn J (Icc 0 l) := by
  have hj := increasing he.area ((dt_ae_closed 0 l).mono fun t ht =>
    mul_nonneg (sq_nonneg _) (he.norm t ht))
  have hs := increasing he.slope ((dt_ae_closed 0 l).mono fun t ht =>
    add_nonneg (he.sq t ht) (mul_nonneg (he.positive t ht) (he.norm t ht)))
  have hu (t) (ht : t ∈ Icc 0 l) := he.flat.ge.trans (hs (left_mem_Icc.mpr hl) ht ht.1)
  exact ⟨increasing he.amp ((dt_ae_closed 0 l).mono fun t ht => mul_nonneg zero_le_two (hu t ht)),
    hs,increasing he.speed ((dt_ae_closed 0 l).mono fun t ht => mul_nonneg zero_le_two
      (add_nonneg (mul_nonneg (he.positive t ht) (hu t ht))
        (he.start.ge.trans (hj (left_mem_Icc.mpr hl) ht ht.1)))),hj⟩

end HeatSelection.Cubic
