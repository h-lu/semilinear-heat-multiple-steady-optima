module

public import HeatProof.ClockApproximation

/-!
# Logarithmic energy centering with one or two ordinary endpoints
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
variable {a b s t r u v k c e A B C L M R : ℝ} {f f' j j' : ℝ → ℝ}


def rightLog (c x : ℝ) := Real.log (x+x)-Real.log c/2
def leftLog (c x : ℝ) := -rightLog c (-x)
def initialRead (c k e y : ℝ) := clockRead (c*e) y - (k⁻¹-1/2)*Real.log e

theorem ClockBound.center {y z D : ℝ} (h : ClockBound a b r M (c*e) y z)
    (ht : t-D = b-a) (hk : 0 < k) :
    |Real.log e+k*r*t - k*((clockRead (c*e) z+Real.log e/2)-initialRead c k e y+r*D)| ≤
      k*M*(z-y) := by
  unfold ClockBound at h
  rw [← ht] at h
  rw [show Real.log e+k*r*t - k*((clockRead (c*e) z+Real.log e/2)-initialRead c k e y+r*D) =
    -k*(clockRead (c*e) z-clockRead (c*e) y-r*(t-D)) by
      unfold initialRead
      field_simp
      ring,abs_mul,abs_neg,abs_of_pos hk,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hk.le

variable {F E : ℕ → ℝ} {y z : ℝ → ℕ → ℝ} {l h D p : ℝ → ℝ}

theorem centered_approximation (hk : 0 < k) (hc : 0 < c)
    (he : Tendsto E atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < E n)
    (hl : Tendsto l atTop (𝓝 0)) (hd : Tendsto h atTop (𝓝 0))
    (hb : ∀ᶠ A in atTop, 0 < h A ∧ Tendsto (y A) atTop (𝓝 (l A)) ∧
      Tendsto (z A) atTop (𝓝 (h A)) ∧
      Tendsto (fun n => initialRead c k (E n) (y A n)) atTop (𝓝 (p A)) ∧
      ∀ᶠ n in atTop, ∃ a b, F n-D A = b-a ∧ ClockBound a b r M (c*E n) (y A n) (z A n)) :
    Approximates (fun n => Real.log (E n)+k*r*F n)
      (fun A => k*(rightLog c (h A)-p A+r*D A)) := by
  have hi := (hd.sub hl).const_mul (k*M)
  rw [sub_self,mul_zero] at hi
  apply approximate_by (g := fun A n => k*((clockRead (c*E n) (z A n)+Real.log (E n)/2)-
    initialRead c k (E n) (y A n)+r*D A)) (b := fun A n => k*M*(z A n-y A n)) hi
  filter_upwards [hb] with A ⟨ha,hy,hz,hu,ht⟩
  exact ⟨((((read_right hc he hp hz ha).sub hu).add_const (r*D A)).const_mul k),
    (hz.sub hy).const_mul (k*M), ht.mono (fun _ ⟨_,_,hv,hw⟩ => hw.center hv hk)⟩

end Datum.Bounds.Patch
end HeatSelection.Switch
