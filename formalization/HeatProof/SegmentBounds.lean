module

public import HeatProof.PairAverage

/-!
# Forward and backward lag estimates for strong graphs on translated intervals
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L : ℝ}

theorem Derivatives.translate {r : ℝ} (hx : Derivatives (r+s) (r+T) x v h) :
    Derivatives s T (offset r x) (offset r v) (offset r h) :=
  ⟨hx.1.comp_measurePreserving (dt_offset r s T),hx.2.1.comp_measurePreserving (dt_offset r s T),
    hx.primitive.offset.2,(dt_offset r s T).quasiMeasurePreserving.ae hx.2.2.2⟩

theorem Derivatives.move (hx : Derivatives s T x v h) :
    Derivatives 0 (T-s) (offset s x) (offset s v) (offset s h) :=
  Derivatives.translate (by simpa using hx)

theorem Derivatives.lag (hx : Derivatives s T x v h) (hg : Allowed g)
    (ht : 0 < T-s) (ht' : T-s ≤ 1) (hm : ∀ᵐ r ∂dt s T, ‖v r-h r‖ ≤ M) (hM : 0 ≤ M) :
    BoundedBy (x T) (nashFactor g * fourth (T-s) * (‖x s‖/(T-s)+10*M)) := by
  have hy := hx.move.linear ht.le
  have hh := hy.lag_bound hg ht ht' ((dt_offset_zero s T).quasiMeasurePreserving.ae hm) hM
  simpa only [offset_zero,offset_end] using hh

theorem Derivatives.unit (hx : Derivatives s T x v h) (hg : Allowed g)
    (ht : T-s = 1) (hi : ‖x s‖ ≤ R)
    (hm : ∀ᵐ r ∂dt s T, ‖v r-h r‖ ≤ M) (hM : 0 ≤ M) :
    BoundedBy (x T) (smoothSize g R M) := by
  have hy := hx.lag hg (ht.symm ▸ one_pos) ht.le hm hM
  rw [ht,fourth_one,mul_one,div_one] at hy
  exact hy.mono (mul_le_mul_of_nonneg_left (add_le_add_left hi _) (nashFactor_pos g).le)

theorem Derivatives.unit_back (hx : Derivatives s T x v h) (hg : Allowed g)
    (ht : T-s = 1) (hi : ‖x T‖ ≤ R)
    (hm : ∀ᵐ r ∂dt s T, ‖-v r-h r‖ ≤ M) (hM : 0 ≤ M) :
    BoundedBy (x s) (smoothSize g R M) := by
  have hy := hx.move.reverse_full
  have h₀ := (backwards_whole (T-s)).quasiMeasurePreserving.ae
    ((dt_offset_zero s T).quasiMeasurePreserving.ae hm)
  have hh := hy.unit hg (by rwa [sub_zero]) (by simpa using hi) h₀ hM
  simpa using hh

theorem PairForces.window (hf : PairForces s T x p v q h l L)
    (hg : Allowed g) (hx : Derivatives s T x v h) (hp : Derivatives s T p q l)
    (hL : 0 ≤ L) (hs : s ≤ t-1) (ht : t+1 ≤ T) (hR : 0 ≤ R)
    (hb : ∀ r ∈ Icc (t-1) (t+1), pairSq (x r) (p r) ≤ R^2) :
    BoundedBy (x t) (smoothSize g R (Real.sqrt L * R)) ∧
    BoundedBy (p t) (smoothSize g R (Real.sqrt L * R)) := by
  have he : t-1 ≤ t+1 := by linarith
  have h₁ := hb _ (left_mem_Icc.mpr he)
  have h₂ := hb _ (right_mem_Icc.mpr he)
  have hm : ∀ᵐ r ∂dt (t-1) (t+1),
      ‖v r-h r‖ ≤ Real.sqrt L * R ∧ ‖-q r-l r‖ ≤ Real.sqrt L * R := by
    filter_upwards [ae_mono (dt_mono hs ht) hf,dt_ae_closed (t-1) (t+1)] with r hr hw
    have hh := hr.trans (mul_le_mul_of_nonneg_left (hb r hw) hL)
    unfold pairSq at hh
    constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
      rw [mul_pow,Real.sq_sqrt hL] <;>
        linarith only [hh,sq_nonneg ‖v r-h r‖,sq_nonneg ‖-q r-l r‖]
  have hl : t-1 ≤ t := by linarith
  have hu : t ≤ t+1 := by linarith
  exact ⟨(hx.restrict hs (hu.trans ht)).unit hg (by ring)
      (le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h₁) hR)
      (ae_mono (dt_mono le_rfl hu) (hm.mono fun _ h => h.1)) (by positivity),
    (hp.restrict (hs.trans hl) ht).unit_back hg (by ring)
      (le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans h₂) hR)
      (ae_mono (dt_mono hl le_rfl) (hm.mono fun _ h => h.2)) (by positivity)⟩

end HeatSelection
