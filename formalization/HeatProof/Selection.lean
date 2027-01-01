module

public import HeatProof.LongVisits

/-!
# The inclusive active-set test at the reduced-value limit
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

variable {K : Set (H g)} {η : ℝ}

theorem ValueLimit.entry_budget (h : ValueLimit P W) (hp : Model P)
    (hy : ∀ n, Heat P (Durs n) x (V n) (Y n))
    (hq : Tendsto q atTop (𝓝 R)) (he : ∀ n, excess P (Durs n) (V n) (Y n) ≤ q n)
    (hc : Tendsto (fun n => Y n (Durs n)) atTop (𝓝 c))
    (hδ : R + W c ≤ W x + δ) (hB : BoundedTime P x δ K) (hη : 0 < η) :
    ∃ B : ℝ, ∀ n, outside K η 0 (Durs n) (Y n) ≤ B := by
  choose U Z hz hJ using fun n => hp.optimal_exists (Nat.cast_nonneg (α := ℝ) n) (Y n (Durs n))
  let T (n : ℕ) := Durs n + n
  let U' (n : ℕ) := joinAt (Durs n) (V n) (U n)
  let Z' (n : ℕ) := joinAt (Durs n) (Y n) (Z n)
  have ht : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (hy n).1) tendsto_natCast_atTop_atTop
  have hY (n : ℕ) : Heat P (T n) x (U' n) (Z' n) := (hy n).join (hz n).1 hp
  have hh (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      cost P (T n) (U' n) (Z' n) - value P (T n) x ≤ δ + ε := by
    have hl := (hq.add (h.variable_time hp hc tendsto_natCast_atTop_atTop)).sub
      ((h.point x).comp ht)
    have hs : R + W c - W x < δ + ε := by linarith only [hδ,hε]
    filter_upwards [hl.eventually_lt_const hs] with n hn
    have hi : excess P (T n) (U' n) (Z' n) =
        excess P (Durs n) (V n) (Y n) + reduced P n (Y n (Durs n)) := by
      unfold T U' Z'
      rw [(hy n).join_excess (hz n).1 hp]
      simp only [excess,hJ,reduced]
    have he' := he n
    simp only [excess,reduced,Function.comp_apply] at hi hn he'
    linarith only [hi,hn,he']
  obtain ⟨B,h⟩ := hB T U' Z' ht hY hh η hη
  refine ⟨B,fun n => ?_⟩
  have hi := h n
  unfold T Z' at hi
  rw [outside_join K η (hy n).1 (hz n).1.1 (hz n).1.2.2.2.1.symm] at hi
  exact (le_add_of_nonneg_right (outside_nonneg _ _ _ _ _)).trans hi

theorem ValueLimit.inclusion (h : ValueLimit P W) (hp : Model P)
    (hk : IsClosed K) (hB : BoundedTime P x δ K) : active P W x δ ⊆ K := by
  rintro c ⟨hc,hδ⟩
  by_contra hn
  obtain ⟨r,hr⟩ := hp.price_finite hc x
  rw [hr,h.exit hp hc,← EReal.coe_add,EReal.coe_le_coe_iff] at hδ
  obtain ⟨η,L,V,Y,q,hη,hy,hq,he,hc',hO⟩ := hp.long_entry hc hk hn hr
  obtain ⟨B,hb⟩ := h.entry_budget hp hy hq he hc' hδ hB hη
  obtain ⟨j,hj⟩ := (hO.eventually (eventually_gt_atTop B)).exists
  exact hj.not_ge (hb j)

theorem ValueLimit.test (h : ValueLimit P W) (hp : Model P) (hk : IsClosed K) :
    active P W x δ ⊆ K ↔ BoundedTime P x δ K :=
  ⟨h.bounded_time hp,h.inclusion hp hk⟩

end HeatSelection
