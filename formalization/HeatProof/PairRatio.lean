module

public import HeatProof.GroundGap

/-!
# Bounded positive quotients of the two elliptic fields
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Bounds
variable {D : Datum g} {b : Bounds D} {w : D.Well} {X Z : H g}


def bottom (b : Bounds D) := b.c/b.C
def top (b : Bounds D) := b.C/b.c

theorem high (b : Bounds D) : 0 < b.C := lt_of_lt_of_le one_pos b.large
theorem low_pos (b : Bounds D) : 0 < b.bottom := div_pos b.pos b.high
theorem top_pos (b : Bounds D) : 0 < b.top := div_pos b.high b.pos

def Pair (b : Bounds D) (X Z : H g) : Prop :=
  Between X b.c b.C ∧ Between Z b.c b.C

theorem fits_pair (h : b.Fits w) : Pair b (-w.A) (-w.R) := h

theorem refPair (b : Bounds D) : Pair b D.Y D.P := by
  have h := b.pos
  exact ⟨b.state.weaken D.hg (by linarith) (by linarith),
    b.adjoint.weaken D.hg (by linarith) (by linarith)⟩

namespace Pair
variable (p : Pair b X Z)
include p

theorem floor : Picone.Floor X b.c := p.1.mono fun _ h => h.1

theorem positive : ∀ᵐ ξ ∂dx g, 0 < X ξ := p.floor.strict D.hg b.pos

theorem reverse : Pair b Z X := ⟨p.2,p.1⟩

theorem upper : WallBound Z b.C := by
  filter_upwards [p.reverse.positive,p.2] with ξ h hs
  rw [abs_of_pos h]; exact hs.2

theorem quotient : ∀ᵐ ξ ∂dx g, b.bottom ≤ Z ξ/X ξ ∧ |Z ξ/X ξ| ≤ b.top := by
  filter_upwards [p.1,p.2,p.positive,p.floor.ratio D.hg b.pos p.upper] with ξ ha hb hc he
  refine ⟨?_,he⟩
  rw [bottom,div_le_div_iff₀ b.high hc]
  linarith only [mul_le_mul_of_nonneg_left ha.2 b.pos.le,
    mul_le_mul_of_nonneg_right hb.1 b.high.le]

def Q : Op g := (p.floor.factor D.hg b.pos p.upper).choose

theorem action : ActsAs p.Q (fun ξ => Z ξ/X ξ) :=
  (p.floor.factor D.hg b.pos p.upper).choose_spec.1

theorem apply : p.Q X = Z := (p.floor.factor D.hg b.pos p.upper).choose_spec.2

theorem diag : Diagonal p.Q := ⟨_,p.action⟩

theorem lower : ∀ᵐ ξ ∂dx g, b.bottom * X ξ ≤ p.Q X ξ := by
  rw [p.apply]
  filter_upwards [p.positive,p.quotient] with ξ hx hq
  exact (le_div_iff₀ hx).mp hq.1

theorem norm (x : H g) : ‖p.Q x‖ ≤ b.top*‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [p.action x,p.quotient] with ξ he hq
  rw [he,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hq.2 (norm_nonneg _)

end Pair
end Datum.Bounds
end HeatSelection.Switch
