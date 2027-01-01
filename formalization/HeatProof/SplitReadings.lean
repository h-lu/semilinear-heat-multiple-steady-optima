module

public import HeatProof.SplitClocks

/-!
# Logarithmic endpoint contributions on the switching side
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


def index (u : H g) : ℕ := if h.sigma u < -w.d then 1 else 2

theorem index_cases (u : H g) : h.index u = 1 ∨ h.index u = 2 := by
  unfold index
  split <;> simp

theorem index_pos (u : H g) : 0 < (h.index u:ℝ) := by
  rcases h.index_cases u with he|he <;> rw [he] <;> norm_num

theorem index_left (u : H g) : h.index u = 1 ↔ h.sigma u < -w.d := by
  unfold index
  split <;> simp_all

theorem index_tie (hs : h.sigma u ≤ -w.d) : h.index u = 2 ↔ h.sigma u = -w.d := by
  unfold index
  split
  · rename_i hh; simp [hh.ne]
  rename_i hh
  simp [le_antisymm hs (not_lt.mp hh)]

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem initial_reading (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u ≤ -w.d) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |clockRead (h.h.passWeight true*h.value (F n) (Z n)) ((h.left (F n) (Z n)).1+w.d)-
        ((h.index u:ℝ)⁻¹-1/2)*Real.log (h.value (F n) (Z n))| ≤ B := by
  have hp := h.flat.pass_pos true
  rcases hs.eq_or_lt with hh|hh
  · rw [(h.index_tie hs).mpr hh]
    let c := P.startFactor*fastFactor D (h.h.passWeight true)
    have hc : 0 < c := mul_pos P.startFactor_pos (fastFactor_pos D hp)
    refine ⟨Real.arsinh c,Real.arsinh_nonneg_iff.mpr hc.le,?_⟩
    filter_upwards [i.launch (b := true) hu hh] with n hn
    norm_num
    have he := hn.read_bound hp
    rw [show w.location true = -w.d from rfl,sub_neg_eq_add] at he
    exact he
  have hi := i.positive hu (hs.trans (neg_nonpos.mpr w.d_pos.le))
  have he := read_left (h.flat.pass_pos true) i.energy hi ((i.left_lim hu).fst_nhds.add_const w.d)
    (show (h.trace u).1+w.d < 0 from by change h.sigma u+w.d < 0;linarith only [hh])
  rw [(h.index_left u).mpr hh,Nat.cast_one,inv_one]
  obtain ⟨B,hB,hb⟩ := bounded_read he
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with n hn
  rwa [show (1-(1:ℝ)/2)*Real.log (h.value (F n) (Z n)) =
    Real.log (h.value (F n) (Z n))/2 by ring]

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
