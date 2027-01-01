module

public import HeatProof.ReadingSigns

/-!
# Centered logarithms for ordinary passages and turns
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


def elapsed (P : Settings D K) (w : D.Well) (s t : ℝ) :=
  2*P.L+P.p.lag w+s+t

theorem elapsed_eq : T-elapsed P w s t = (P.finish w T-t)-(P.L+s) := by
  rw [finish,late,elapsed]
  ring

def logTime (k T : ℝ) (X : ℝ → E g) := Real.log (h.value T X)+k*w.rate false*T

def ordinaryRead (u : H g) (p : Dial) (c A : ℝ) :=
  rightLog c (p (h.h.flight h.goal (-A)))-leftLog c (p (h.h.flight (h.trace u) A))+
    w.rate false*elapsed P w A A

def Timing (u : H g) (k : ℝ) (q : ℝ → ℝ) :=
  ∀ ⦃F Z⦄, h.Runs F Z → (∀ n, (Z n 0).1 = u) →
    Approximates (fun n => h.logTime k (F n) (Z n)) q

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem ordinary (hu : ∀ n, (Z n 0).1 = u) (hs : -w.d < h.sigma u)
    (p : Dial) (hc : 0 < c) {M : ℝ}
    (hh : ∀ᶠ A in atTop, p (h.h.flight (h.trace u) A) < 0 ∧ 0 < p (h.h.flight h.goal (-A)))
    (hb : ∀ᶠ A in atTop, ∀ᶠ n in atTop, ClockBound (P.L+A) (P.finish w (F n)-A)
      (w.rate false) M (c*|h.value (F n) (Z n)|)
      (p (h.phase (F n) (Z n) (P.L+A))) (p (h.phase (F n) (Z n) (P.finish w (F n)-A)))) :
    Approximates (fun n => h.logTime 1 (F n) (Z n)) (h.ordinaryRead u p c) := by
  have he := i.energy.abs
  rw [abs_zero] at he
  have hp : ∀ᶠ n in atTop, 0 < |h.value (F n) (Z n)| := by
    rcases le_or_gt (h.sigma u) 0 with ha|ha
    · exact (i.positive hu ha).mono fun n hn => abs_pos.mpr hn.ne'
    exact (i.negative hu ha).mono fun n hn => abs_pos.mpr hn.ne
  have hl := (p.continuous.tendsto 0).comp (h.trace_ends (i.bound_start hu) hs)
  have hr := (p.continuous.tendsto 0).comp h.return_zero
  rw [map_zero] at hl hr
  have ht := centered_approximation (F := F) (r := w.rate false) (M := M)
    (y := fun A n => p (h.phase (F n) (Z n) (P.L+A)))
    (z := fun A n => p (h.phase (F n) (Z n) (P.finish w (F n)-A)))
    (D := fun A => elapsed P w A A) (p := fun A => leftLog c (p (h.h.flight (h.trace u) A)))
    one_pos hc he hp hl hr
  unfold logTime ordinaryRead
  simp only [Function.comp_def,one_mul,Real.log_abs] at ht ⊢
  apply ht
  filter_upwards [hh,hb] with A ha hA
  have hy := (p.continuous.tendsto _).comp (i.enter_lim hu A)
  have hz := (p.continuous.tendsto _).comp (i.leave_lim A)
  refine ⟨ha.2,hy,hz,?_,hA.mono fun n hn => ⟨_,_,elapsed_eq,hn⟩⟩
  apply (read_left hc he hp hy ha.1).congr
  intro n
  rw [initialRead,inv_one,Function.comp_apply]
  ring

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
