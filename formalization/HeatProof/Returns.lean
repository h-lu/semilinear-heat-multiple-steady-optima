module

public import HeatProof.Critical

/-!
# Long visits force a return in state and prefix excess together
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


theorem return_cover {X : Type} [MetricSpace X] {Q : Set X} (hq : IsCompact Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {A : Set ℝ} {F : ℝ → X}, MapsTo F A Q → B < volume.real A →
      ∃ p ∈ A, ∃ q ∈ A, 1 ≤ q-p ∧ dist (F p) (F q) < ε := by
  classical
  obtain ⟨S,_,hf,hc⟩ := hq.finite_cover_balls (half_pos hε)
  let D := hf.toFinset
  refine ⟨D.card * 2,by positivity,fun {A F} hF hB => ?_⟩
  by_contra! hn
  let U (i : X) := {t ∈ A | dist (F t) i < ε/2}
  have hb (i : X) : volume.real (U i) ≤ 2 := by
    rcases (U i).eq_empty_or_nonempty with h | ⟨r,hr⟩
    · simp [h]
    have h (p q : ℝ) (hp : p ∈ U i) (hq : q ∈ U i) : q-p < 1 := by
      by_contra! h
      exact (hn p hp.1 q hq.1 h).not_gt
        ((dist_triangle_right _ _ i).trans_lt ((add_lt_add hp.2 hq.2).trans_eq (add_halves ε)))
    have hs : U i ⊆ Icc (r-1) (r+1) := fun q hq =>
      ⟨by linarith only [h q r hq hr],by linarith only [h r q hr hq]⟩
    apply (measureReal_mono hs measure_Icc_lt_top.ne).trans
    rw [Real.volume_real_Icc_of_le (by linarith)]
    linarith
  have h : A = ⋃ i ∈ D, U i := by
    ext r
    constructor
    · intro hr
      obtain ⟨i,hi,hd⟩ := mem_iUnion₂.mp (hc (hF hr))
      exact mem_iUnion₂.mpr ⟨i,hf.mem_toFinset.mpr hi,hr,hd⟩
    · intro hr
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hr
      exact hi.1
  apply hB.not_ge
  rw [h]
  exact (measureReal_biUnion_finset_le D U).trans
    ((Finset.sum_le_sum fun i _ => hb i).trans (by simp))

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

theorem Model.prefix_compact (hp : Model P) (R E : ℝ) :
    ∃ Q : Set (H g × ℝ), IsCompact Q ∧
      ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g}, ‖x‖ ≤ R → Heat P T x u y →
        cost P T u y - value P T x ≤ E →
        MapsTo (fun t => (y t,excess P t u y)) (Icc 1 T) Q := by
  obtain ⟨K,hK,h⟩ := hp.cut_compact R E one_pos
  obtain ⟨M,_,hi⟩ := hp.portion_bound R E
  obtain ⟨C,_,hc⟩ := hp.reduced_bound R
  refine ⟨_,hK.prod (isCompact_Icc (a := -C) (b := M)),fun hx hy he t ht =>
    ⟨h hx hy he t ht,?_,?_⟩⟩
  · have h₀ := zero_le_one.trans ht.1
    exact ((abs_le.mp (hc h₀ hx)).1).trans (sub_le_sub_right
      ((hy.restrict hp.geometry h₀ ht.2).value_le hp) _)
  · have hi' := hi hx hy he le_rfl (zero_le_one.trans ht.1) ht.2
    rw [sub_zero] at hi'
    exact hi'

theorem Heat.part_excess (hy : Heat P T x u y) (hp : Model P) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ T) :
    excess P (b-a) (offset a u) (offset a y) = excess P b u y - excess P a u y := by
  have h : cost P a u y + action P u y a b = cost P b u y := hy.action_add hp le_rfl ha hab hb
  simp only [excess,part_cost,← h]
  ring

theorem Model.return_pair (hp : Model P) (R E : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g} {A : Set ℝ},
      ‖x‖ ≤ R → Heat P T x u y → cost P T u y - value P T x ≤ E →
      A ⊆ Icc 1 T → B < volume.real A →
      ∃ p ∈ A, ∃ q ∈ A, 1 ≤ q-p ∧ dist (y p) (y q) < ε ∧
        excess P (q-p) (offset p u) (offset p y) ≤ ε := by
  obtain ⟨Q,hQ,hm⟩ := hp.prefix_compact R E
  obtain ⟨B,hB,h⟩ := return_cover hQ hε
  refine ⟨B,hB,fun {T x u y A} hx hy he ha hb => ?_⟩
  obtain ⟨p,hp',q,hq',hl,hd⟩ := h
    ((hm hx hy he).mono_left ha) hb
  rw [Prod.dist_eq,max_lt_iff] at hd
  refine ⟨_,hp',_,hq',hl,hd.1,?_⟩
  rw [hy.part_excess hp (zero_le_one.trans (ha hp').1) (by linarith) (ha hq').2]
  have h₁ := hd.2
  rw [Real.dist_eq,abs_sub_comm] at h₁
  exact le_trans (le_abs_self _) h₁.le

end HeatSelection
