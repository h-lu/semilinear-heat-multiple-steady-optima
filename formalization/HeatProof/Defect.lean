module

public import HeatProof.SelectionTheorem

/-!
# Defect on arbitrary subintervals of the original control problem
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

def defect (P : Problem g) (W : H g → ℝ) (u : Input g) (y : Path g) (a b : ℝ) :=
  action P u y a b - rho P * (b-a) + W (y b) - W (y a)

theorem defect_full (P : Problem g) (W : H g → ℝ) (u : Input g) (y : Path g) (T : ℝ) :
    defect P W u y 0 T = excess P T u y + W (y T) - W (y 0) := by
  rw [defect,sub_zero];rfl

theorem defect_part (P : Problem g) (W : H g → ℝ) (u : Input g) (y : Path g) (a b : ℝ) :
    defect P W u y a b = defect P W (offset a u) (offset a y) 0 (b-a) := by
  rw [defect_full,excess,part_cost,offset_zero,offset_end];rfl

theorem Heat.defect_add (hy : Heat P T x u y) (hp : Model P) (W : H g → ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (ht : t ≤ T) :
    defect P W u y a b + defect P W u y b t = defect P W u y a t := by
  unfold defect
  rw [← hy.action_add hp ha hab hbt ht]
  ring

theorem Heat.defect_nonneg (hy : Heat P T x u y) (hp : Model P) (hl : ValueLimit P W)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : 0 ≤ defect P W u y a b := by
  have hd := hl.domination hp (hy.part hp.geometry ha hab hb)
  rw [defect_part,defect_full,offset_zero]
  exact sub_nonneg.mpr hd

theorem Heat.defect_le (hy : Heat P T x u y) (hp : Model P) (hl : ValueLimit P W)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (ht : t ≤ T) :
    defect P W u y a b ≤ defect P W u y 0 t := by
  rw [← hy.defect_add hp W le_rfl ha (hab.trans hbt) ht,
    ← hy.defect_add hp W ha hab hbt ht]
  exact (le_add_of_nonneg_right (hy.defect_nonneg hp hl (ha.trans hab) hbt ht)).trans
    (le_add_of_nonneg_left (hy.defect_nonneg hp hl le_rfl ha ((hab.trans hbt).trans ht)))

theorem ValueLimit.continuous (hl : ValueLimit P W) (hp : Model P) : Continuous W := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K,hK⟩ := hl.lipschitz hp (show 0 ≤ ‖x‖+1 by positivity)
  exact (hK.continuousOn.continuousAt (Metric.closedBall_mem_nhds_of_mem
    (mem_ball_zero_iff.mpr (lt_add_one ‖x‖))))

theorem Heat.defect_prefix (hy : Heat P T x u y) (hp : Model P)
    (W : H g → ℝ) (ht : t ∈ Icc 0 T) :
    defect P W u y 0 t ≤ cost P T u y - value P T x +
      (reduced P T x - W x) - (reduced P (T-t) (y t) - W (y t)) := by
  have he := hy.action_add hp le_rfl ht.1 ht.2 le_rfl
  rw [defect,hy.2.2.2.1]
  have hi := hy.suffix_value hp ht
  unfold reduced cost
  unfold action at *
  linarith only [he,hi]

end HeatSelection
