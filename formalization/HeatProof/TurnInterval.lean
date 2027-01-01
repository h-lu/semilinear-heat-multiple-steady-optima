module

public import HeatProof.TurnEnds

/-!
# Confinement between two close visits on a negative level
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


def Confined (h : P.Prepared w) (T : ℝ) (X : ℝ → E g) (A r : ℝ) :=
  ∀ t ∈ Icc (P.L+A) (P.finish w T-A), InCone P.m r (h.phase T X t)

theorem Frame.confined {h : P.Prepared w} (i : h.Frame T X) (hA : 0 ≤ A)
    (hc : 0 < c) (hr : ratio P.m*c ≤ r)
    (hx : (h.phase T X (P.L+A)).1 < c)
    (hy : (h.phase T X (P.finish w T-A)).1 < c)
    (he : -(P.m.coef/16*(c^2)^2) ≤ h.value T X)
    (hn : h.value T X < 0) : h.Confined T X A r := by
  intro t ht
  have hi := trimmed P w T hA
  have hj := hi ht
  have hh := i.on_right hn hj
  have hd := h.flat.cone_bound (i.leg.inside _ hj) hh ((i.conserve hj).trans_le hn.le)
  refine ⟨hh,hd.trans ((mul_le_mul_of_nonneg_left ?_ (ratio_pos P.m).le).trans hr),hd⟩
  by_contra! hm
  exact hy.not_ge (i.leg.to_right h.flat hi ht hc hx hm.le
    (he.trans_eq (i.conserve hj).symm)).1

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem confine (hu : ∀ n, (Z n 0).1 = u) (hs : 0 < h.sigma u) (hr : 0 < r) :
    ∀ᶠ A in atTop, ∀ᶠ n in atTop, h.Confined (F n) (Z n) A r := by
  let c := r/ratio P.m
  have hc : 0 < c := div_pos hr (ratio_pos P.m)
  have hk : ratio P.m*c = r := mul_div_cancel₀ _ (ratio_pos P.m).ne'
  have h₀ : -(P.m.coef/16*(c^2)^2) < 0 := by have := P.m.coef_pos; apply neg_neg_of_pos; positivity
  have hl (x : Spectral.Phase) (hx : InCone P.m (c/2) x) : x.1 < c :=
    ((le_abs_self _).trans ((norm_fst_le _).trans hx.2.1)).trans_lt (half_lt_self hc)
  filter_upwards [eventually_ge_atTop 0,h.turn_ends (i.bound_start hu) hs (half_pos hc)]
    with A hA ha
  filter_upwards [(i.enter_lim hu A).fst_nhds.eventually_lt_const (hl _ ha.1),
    (i.leave_lim A).fst_nhds.eventually_lt_const (hl _ ha.2),
    i.energy.eventually_const_le h₀,i.negative hu hs] with n hx hy he hn
  exact (i.frame n).confined hA hc hk.le hx hy he hn

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
