module

public import HeatProof.CrossingInterior

/-!
# Recovering the state of the finite heat optimum on an interior interval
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


def CloseOn (w : D.Well) (b : Bool) (X : ℝ → E g) (s t A e : ℝ) :=
  ∀ r ∈ Icc (s+A) (t-A), dist (X r).1 (w.site b) < e

theorem CloseOn.mono {b : Bool} (hi : CloseOn w b X s t A e) (hh : A ≤ B) :
    CloseOn w b X s t B e := fun r hr => hi r (Icc_subset_Icc
      (add_le_add_right hh _) (sub_le_sub_left hh _) hr)

def marginLength (P : Settings D K) (w : D.Well) (A : ℝ) := P.L+P.p.lag w+A

theorem with_margin (P : Settings D K) (w : D.Well) (hA : 0 ≤ A) (ht : t ∈ Icc
    (0+marginLength P w A) (T-marginLength P w A)) :
    t ∈ P.zone w T ∧ A ≤ clearance P.L (P.finish w T) t := by
  unfold marginLength at ht
  have hl := P.p.lag_nn w
  unfold zone clearance finish late
  exact ⟨⟨by linarith only [ht.1,hl,hA],by linarith only [ht.2,hA]⟩,
    le_min (by linarith only [ht.1,hl]) (by linarith only [ht.2])⟩

theorem transfer (he : 0 < e) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ A in atTop,
      ∀ ⦃T X⦄, h.Frame T X → ∀ b : Bool, ∀ t ∈ P.zone w T,
        A ≤ clearance P.L (P.finish w T) t → ‖h.phase T X t-saddle w b‖ ≤ R →
          dist (X t).1 (w.site b) < e := by
  have hp := zero_lt_one.trans_le (P.d.coeff_large P.dpos)
  let R := e/2/(6*P.d.coeff P.δ)
  have hr : 0 < R := by unfold R;positivity
  obtain ⟨J,hj⟩ := eventually_atTop.1 ((error_lim P tendsto_abs_atTop_atTop).eventually_lt_const
    (half_pos he))
  refine ⟨R,hr,?_⟩
  filter_upwards [eventually_ge_atTop J] with A hA T X i b t ht hh hx
  have hl := hj _ (hA.trans hh)
  rw [error,abs_of_nonneg (clearance_nn ht)] at hl
  have hd := h.h.shadow_bound (h.phase T X t) (w.location b,0) 0
  rw [shadow_zero,shadow_zero,h.h.restore_point,abs_zero,mul_zero,Real.exp_zero,mul_one] at hd
  have hm := hd.trans ((le_div_iff₀' (by positivity : 0 < 6*P.d.coeff P.δ)).mp hx)
  have hn : ‖X t-h.h.restore (h.phase T X t)‖ < e/2 := (i.strip.close ht).trans_lt hl
  rw [dist_eq_norm]
  exact (norm_fst_le (X t-w.point b)).trans_lt
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt ((add_lt_add_of_lt_of_le hn hm).trans_eq
      (add_halves e)))

end Prepared

end Settings

end Datum
end HeatSelection.Switch
