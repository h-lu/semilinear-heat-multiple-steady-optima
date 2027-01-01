module

public import HeatProof.Tube

/-!
# The uniform positive fraction on all sufficiently long subintervals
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

variable {K : Set (H g)} {η d : ℝ}

theorem outside_many (hs : 0 ≤ s) (ht : t ≤ T) (hL : 0 < L)
    (h : ∀ a, 0 ≤ a → a+L ≤ T → d ≤ outside K η a (a+L) y)
    (n : ℕ) (hn : s+n*L ≤ t) :
    n*d ≤ outside K η s (s+n*L) y := by
  induction n with
  | zero => simpa using outside_nonneg K η s s y
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at hn
    have h₀ : s ≤ s+n*L := le_add_of_nonneg_right (by positivity)
    have h₁ : s+n*L ≤ s+n*L+L := le_add_of_nonneg_right hL.le
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,← add_assoc,← outside_add K η y h₀ h₁]
    exact add_le_add (ih (h₁.trans hn)) (h _ (hs.trans h₀) (hn.trans ht))

theorem outside_fraction (hs : 0 ≤ s) (ht : t ≤ T) (hL : 0 < L) (hd : 0 < d)
    (h : ∀ a, 0 ≤ a → a+L ≤ T → d ≤ outside K η a (a+L) y)
    (hl : 2*L ≤ t-s) :
    d/(2*L)*(t-s) ≤ outside K η s t y := by
  let n := ⌊(t-s)/L⌋₊
  have hm := (div_nonneg ((mul_pos two_pos hL).le.trans hl) hL.le)
  have hn : s+n*L ≤ t := by linarith only [(le_div_iff₀ hL).mp (Nat.floor_le hm)]
  have hn' : (t-s) ≤ 2*L*n := by
    have h₁ : (t-s)/L < n+1 := Nat.lt_floor_add_one _
    linarith only [hl,(div_lt_iff₀ hL).mp h₁]
  refine le_trans ?_ ((outside_many hs ht hL h n hn).trans (outside_mono _ _ _ le_rfl hn))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*L)]
  linarith only [mul_le_mul_of_nonneg_left hn' hd.le]

/-- The last conjunct of Theorem 1.1, with no finiteness assumption. -/
theorem Model.away (hp : Model P) (hl : rho P < m P) : Away P := by
  intro R E _ _
  obtain ⟨M,_,hM⟩ := hp.portion_bound R E
  obtain ⟨L,hL,h⟩ := hp.static_obstruction hl M
  have h₀ := zero_lt_one.trans hL
  obtain ⟨Q,hQ,hq⟩ := hp.cut_compact R E one_pos
  obtain ⟨η,d,hη,hd,H⟩ := hp.tube_window h₀ hQ hp.wells_compact.isClosed h
  refine ⟨η,d/(2*(1+L)),2*(1+L),hη,by positivity,by positivity,?_⟩
  intro T x u y hx hy he s t hs _ ht hst
  refine outside_fraction hs ht (by positivity) hd ?_ hst
  intro a ha hat
  rw [← add_assoc] at hat
  have ha' := add_nonneg ha zero_le_one
  have hb := le_add_of_nonneg_right (a := a+1) h₀.le
  have h₁ := hq hx hy he _ (show a+1 ∈ Icc 1 T from ⟨le_add_of_nonneg_left ha,hb.trans hat⟩)
  have h₂ := (hy.restrict hp.geometry (add_nonneg ha' h₀.le) hat).after hp.geometry ha' h₀.le
  have h₃ := hM hx hy he ha' hb hat
  rw [add_sub_cancel_left,← after_cost] at h₃
  have h₄ := H h₁ h₂ h₃
  rw [outside_after,add_assoc] at h₄
  exact h₄.trans (outside_mono _ _ _ (le_add_of_nonneg_right one_pos.le) le_rfl)

end HeatSelection
