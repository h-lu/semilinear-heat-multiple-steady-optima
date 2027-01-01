module

public import HeatProof.Outside

/-!
# Repetition and arbitrary phases of true periodic responses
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

theorem join_start {E : Type} {p q : ℝ → E} (ha : 0 ≤ a) : joinAt a p q 0 = p 0 :=
  ite_eq_left ha

theorem Loop.join (hy : Loop P a u y) (hz : Loop P b v z) (hp : Model P)
    (he : y 0 = z 0) :
    Loop P (a+b) (joinAt a u v) (joinAt a y z) ∧
      cost P (a+b) (joinAt a u v) (joinAt a y z) = cost P a u y + cost P b v z := by
  have h : Heat P b (y a) v z := by rw [hy.2.2,he]; exact hz.2.1
  rw [Loop,join_start hy.1.le,hy.2.1.join_end h]
  exact ⟨⟨add_pos hy.1 hz.1,hy.2.1.join h hp,hz.2.2.trans he.symm⟩,hy.2.1.join_cost h hp⟩

theorem Loop.copies (hy : Loop P L u y) (hp : Model P) {n : ℕ} (hn : 0 < n) :
    ∃ v z, Loop P (n*L) v z ∧ z 0 = y 0 ∧
      cost P (n*L) v z = n * cost P L u y ∧
      ∀ (K : Set (H g)) (η : ℝ), outside K η 0 (n*L) z = n * outside K η 0 L y := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨u,y,by simpa, rfl,by simp,by simp⟩
  | succ n _ ih =>
    obtain ⟨v,z,hz,he,hc,ho⟩ := ih
    obtain ⟨h,h'⟩ := hz.join hy hp he
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ⟨_,_,h,(join_start hz.1.le).trans he,
      by rw [h',hc,add_mul,one_mul],
      fun K η => by rw [outside_join K η hz.1.le hy.1.le (hz.2.2.trans he),ho,add_mul,one_mul]⟩

theorem Loop.rotate (hy : Loop P L u y) (hp : Model P) (ht : t ∈ Icc 0 L) :
    ∃ v z, Loop P L v z ∧ z 0 = y t ∧ cost P L v z = cost P L u y ∧
      EqOn z (offset t y) (Icc 0 (L-t)) ∧ EqOn (offset (L-t) z) y (Icc 0 t) := by
  have h := hy.2.1.part hp.geometry ht.1 ht.2 le_rfl
  have h' : Heat P t (offset t y (L-t)) u y := by
    rw [offset_end,hy.2.2]
    exact hy.2.1.restrict hp.geometry ht.1 ht.2
  have he := h.join h' hp
  have he' := h.join_end h'
  have hc := h.join_cost h' hp
  rw [sub_add_cancel] at he he' hc
  rw [part_cost,add_comm] at hc
  have h0 := (join_start (p := offset t y) (q := y) h.1).trans (offset_zero t y)
  exact ⟨_,_,⟨hy.1,h0.symm ▸ he,he'.trans h0.symm⟩,h0,
    hc.trans (hy.2.1.action_add hp le_rfl ht.1 ht.2 le_rfl),join_left,
      join_right h'.2.2.2.1.symm ht.1⟩

theorem Loop.cycle_bound (hy : Loop P L u y) (hp : Model P) (hs : StateBound y L S) :
    ∃ v z, Loop P (L+L) v z ∧ z 0 = y 0 ∧ cost P (L+L) v z = 2*cost P L u y ∧
      EqOn (offset L z) y (Icc 0 L) ∧ StateBound z (L+L) S := by
  obtain ⟨h,h'⟩ := hy.join hy hp rfl
  refine ⟨_,_,h,join_start hy.1.le,h'.trans (two_mul _).symm,join_right hy.2.2 hy.1.le,?_⟩
  intro r hr
  rcases le_total r L with h|h
  · rw [join_left (show r ∈ Icc 0 L from ⟨hr.1,h⟩)]
    exact hs r ⟨hr.1,h⟩
  · have h₁ : r-L ∈ Icc 0 L := ⟨sub_nonneg.mpr h,by linarith only [hr.2]⟩
    have h₂ := join_right hy.2.2 hy.1.le h₁
    rw [offset_end] at h₂
    rw [h₂]
    exact hs _ h₁

end HeatSelection
