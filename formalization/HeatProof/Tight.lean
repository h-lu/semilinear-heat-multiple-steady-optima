module

public import HeatProof.InteriorCut

/-!
# What a vanishing defect permits between critical states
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

variable {m₀ : H g} {Z : ℕ → H g}

theorem GlobalTests.same {P : Problem g} (gt : GlobalTests P)
    (hp : Model P) (h : ValueLimit P W) (hx : x ∈ critical P) (hc : c ∈ critical P)
    (hy : ∀ n, Heat P (Durs n) (X n) (V n) (Y n))
    (hs : ∀ n, StateBound (Y n) (Durs n) S)
    (hl : Tendsto X atTop (𝓝 x)) (hr : Tendsto (fun n => Y n (Durs n)) atTop (𝓝 c))
    (he : Tendsto (fun n => excess P (Durs n) (V n) (Y n)) atTop (𝓝 (W x-W c))) :
    x = c := by
  choose Z hZ _ using fun n => hp.heat_exists (hy n).1 x (hy n).2.1
  obtain ⟨hr',he'⟩ := Heat.replay_limit hp hy hs hZ hl tendsto_const_nhds hr
  have hm := he'.add he
  simp only [sub_add_cancel,zero_add] at hm
  have hd := price_upper hZ hr' hm (Eventually.of_forall fun _ => le_rfl)
  by_contra hx'
  have ht := gt.2 x (gt.1.2 ▸ hx) c (gt.1.2 ▸ hc) hx'
  rw [h.exit hp hx,h.exit hp hc] at ht
  have := ht.trans_le (add_le_add_left hd (W c : EReal))
  rw [← EReal.coe_add,sub_add_cancel] at this
  exact (lt_irrefl _ this)

theorem Model.phase_limit (hp : Model P) (hy : ∀ n, Heat P (Durs n) (X n) (V n) (Y n))
    (hs : ∀ n, StateBound (Y n) (Durs n) S) (hl : ∀ n, 1 ≤ Durs n)
    (h : Tendsto X atTop (𝓝 x)) (h' : Tendsto (fun n => Y n (Durs n)) atTop (𝓝 x))
    (he : Tendsto (fun n => excess P (Durs n) (V n) (Y n)) atTop (𝓝 0))
    (ht : ∀ n, p n ∈ Icc 0 (Durs n)) (hm : Tendsto (fun n => Y n (p n)) atTop (𝓝 m₀)) :
    m₀ ∈ critical P := by
  choose Z hZ hD using fun n => (hy n).close hp (hl n)
  have hd := (h.dist h').const_mul (closingFactor g)
  rw [dist_self,mul_zero] at hd
  have h₁ := squeeze_zero (fun _ => dist_nonneg) hD hd
  have h₂ := h.congr_dist h₁
  have h₃ := (Heat.replay_limit hp hy hs (fun n => (hZ n).2.1) h h₂ h').2.add he
  simp only [sub_add_cancel,zero_add] at h₃
  refine ⟨Durs,p,V,Z,fun n => ⟨hl n,hZ n,ht n⟩,h₃,hm.congr_dist ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => (hy n).nonexpansive (hZ n).2.1 hp (ht n)) h₁

theorem ValueLimit.excess_limit (h : ValueLimit P W) (hp : Model P)
    (hy : ∀ n, Heat P (Durs n) (X n) (V n) (Y n))
    (hl : Tendsto X atTop (𝓝 x)) (hr : Tendsto (fun n => Y n (Durs n)) atTop (𝓝 c))
    (hq : Tendsto q atTop (𝓝 0))
    (he : ∀ n, defect P W (V n) (Y n) 0 (Durs n) ≤ q n) :
    Tendsto (fun n => excess P (Durs n) (V n) (Y n)) atTop (𝓝 (W x-W c)) := by
  have hi := squeeze_zero (fun n => (hy n).defect_nonneg hp h le_rfl (hy n).1 le_rfl) he hq
  have hc := h.continuous hp
  have hd := hi.add ((hc.continuousAt.tendsto.comp hl).sub (hc.continuousAt.tendsto.comp hr))
  rw [zero_add] at hd
  exact hd.congr fun n => by
    rw [defect_full,(hy n).2.2.2.1]
    simp only [Function.comp_apply]
    ring

end HeatSelection
