module

public import HeatProof.ArcLimit

/-!
# Controlled exponential growth of sources and complementary solutions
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

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}


variable {d : Decay D} {δ : ℝ}

def ExpBound {B : Type} [NormedAddCommGroup B] (δ R : ℝ) (X : ℝ → B) : Prop :=
  ∀ r, ‖X r‖ ≤ R * Real.exp (δ*|r|)

def Growth {B : Type} [NormedAddCommGroup B] (δ : ℝ) (X : ℝ → B) : Prop :=
  ∃ R, 0 ≤ R ∧ ExpBound δ R X

namespace ExpBound
variable {B : Type} [NormedAddCommGroup B] {x y : ℝ → B} {A : ℝ}

theorem mono (hx : ExpBound δ R x) (h : R ≤ A) : ExpBound δ A x :=
  fun r => (hx r).trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

theorem nonneg (hx : ExpBound δ R x) : 0 ≤ R :=
  (norm_nonneg _).trans (by simpa using hx 0 : ‖x 0‖ ≤ R)

theorem growth (hx : ExpBound δ R x) : Growth δ x := ⟨_,hx.nonneg,hx⟩

theorem raise (hx : ExpBound δ R x) (h : δ ≤ z) : ExpBound z R x :=
  fun r => (hx r).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right h (abs_nonneg _))) hx.nonneg)

theorem across (hx : ExpBound δ R x) (h : 0 ≤ δ) (hz : δ ≤ z) (r t : ℝ) :
    ‖x r‖ ≤ R*Real.exp (δ*|t|)*Real.exp (z*|r-t|) := by
  rw [mul_assoc,← Real.exp_add]
  apply (hx r).trans
  apply mul_le_mul_of_nonneg_left _ hx.nonneg
  apply Real.exp_le_exp.mpr
  have he : |r| ≤ |t|+|r-t| := by simpa using abs_add_le t (r-t)
  linarith only [mul_le_mul_of_nonneg_left he h,mul_le_mul_of_nonneg_right hz (abs_nonneg (r-t))]

theorem within (hx : ExpBound δ R x) (h : 0 ≤ δ) (he : |t| ≤ a) :
    ‖x t‖ ≤ R*Real.exp (δ*a) :=
  (hx t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left he h)) hx.nonneg)

theorem sub (hx : ExpBound δ R x) (hy : ExpBound δ A y) : ExpBound δ (R+A) (x-y) := by
  intro t
  rw [Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hx _) (hy _))

theorem add (hx : ExpBound δ R x) (hy : ExpBound δ A y) : ExpBound δ (R+A) (x+y) := by
  intro t
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hx _) (hy _))

variable [NormedSpace ℝ B]

theorem map {B' : Type} [NormedAddCommGroup B'] [NormedSpace ℝ B']
    (hx : ExpBound δ R x) (L : B →L[ℝ] B') : ExpBound δ (‖L‖*R) (fun t => L (x t)) := by
  intro r
  rw [mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx r) (norm_nonneg _))

end ExpBound

theorem Growth.sub {B : Type} [NormedAddCommGroup B] {x y : ℝ → B}
    (hx : Growth δ x) (hy : Growth δ y) : Growth δ (x-y) := by
  obtain ⟨_,_,h⟩ := hx
  obtain ⟨_,_,k⟩ := hy
  exact (h.sub k).growth

theorem FastOn.sub (h : FastOn D S X) (p : FastOn D S Y) : FastOn D S (X-Y) := by
  intro t ht
  simp only [Datum.IsFast,Pi.sub_apply,map_sub,(h _ ht).1,(p _ ht).1,(h _ ht).2,(p _ ht).2,
    sub_zero,and_self]

theorem FastOn.mono (h : FastOn D S X) (hi : I ⊆ S) : FastOn D I X :=
  fun _ ht => h _ (hi ht)

end Spectral
end HeatSelection.Switch
