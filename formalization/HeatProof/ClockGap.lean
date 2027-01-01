module

public import HeatProof.ClockSite

/-!
# A local obstruction to ordered speeds at unequal energies
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}

namespace Prepared
variable {P} (h : P.Prepared w)


def Faster (h : P.Prepared w) (T : ℝ) (X Y : ℝ → E g) (p : Dial) (A : ℝ) :=
  ∀ s ∈ Icc (P.L+A) (P.finish w T-A), ∀ t ∈ Icc (P.L+A) (P.finish w T-A),
    p (h.phase T X s) = p (h.phase T Y t) →
    p (h.h.dynamics (h.phase T Y t)) < p (h.h.dynamics (h.phase T X s))

def Resolves (h : P.Prepared w) (T : ℝ) (X Y : ℝ → E g) (p : Dial) (A M : ℝ) :=
  ∀ t ∈ Icc (P.L+A) (P.finish w T-A), h.h.Measures p M (h.phase T X t) (h.phase T Y t)

theorem trimmed (P : Settings D K) (w : D.Well) (T : ℝ) (ha : 0 ≤ A) :
    Icc (P.L+A) (P.finish w T-A) ⊆ P.zone w T :=
  Icc_subset_Icc (le_add_of_nonneg_right ha) (sub_le_self _ ha)

namespace Frame
variable {h} (i : h.Frame T X)
include i
variable {p : Dial} {M J : ℝ}


theorem gap_bound (j : h.Frame T Y) (b : Bool) (ha : 0 ≤ A)
    (hf : h.Faster T X Y p A) (hm : h.Resolves T X Y p A M)
    (hl : h.MarginAt T X Y p (P.L+A) c B) (hk : h.MarginAt T X Y p (P.finish w T-A) c B)
    (hb : 0 ≤ B) (h₁ : P.L+A ≤ s-B) (h₂ : s+1+B ≤ P.finish w T-A)
    (hx : ∀ t ∈ Icc s (s+1), ‖h.phase T X t-(w.location b,0)‖ ≤ r)
    (hy : ∀ t ∈ Icc s (s+1), ‖h.phase T Y t-(w.location b,0)‖ ≤ r)
    (hr : 0 ≤ r) (hn : 0 ≤ M) :
    h.gap T X Y ≤ 12*D.inertia*r*(M*(3*‖p‖*B)) := by
  have hi := trimmed P w T ha
  have hh := i.leg.order h.flat p j.leg hi hf
  have hc : ∀ t ∈ Icc (P.L+A) (P.L+A+B), c ≤ p (h.h.dynamics (h.phase T X t)) := by
    intro t ht
    apply hl.2 _ (hi ⟨ht.1,by linarith only [ht.2,h₁,h₂,hb]⟩)
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
    linarith only [ht.2]
  have hd : ∀ t ∈ Icc (P.finish w T-A-B) (P.finish w T-A),
      c ≤ p (h.h.dynamics (h.phase T X t)) := by
    intro t ht
    apply hk.2 _ (hi ⟨by linarith only [ht.1,h₁,h₂,hb],ht.2⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith only [ht.1]
  obtain ⟨t,ht,he⟩ := hh.window h₁ h₂ hb hl.1 hk.1 hc hd
  have hs : t ∈ Icc (P.L+A) (P.finish w T-A) :=
    ⟨by linarith only [ht.1,h₁,hb],by linarith only [ht.2,h₂,hb]⟩
  have ht' := hi hs
  have hg := h.flat.near_cost b (i.leg.inside t ht') (j.leg.inside t ht') (hx t ht) (hy t ht)
  rw [i.conserve ht',j.conserve ht'] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left ((hm _ hs).trans
    (mul_le_mul_of_nonneg_left he hn)) (by have := D.inertia_pos;positivity))

end Frame

end Prepared

end Settings

end Datum
end HeatSelection.Switch
