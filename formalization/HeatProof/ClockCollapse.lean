module

public import HeatProof.ClockGap

/-!
# Exclusion of two unequal energies by arbitrarily small local gradients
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

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

variable {p : Dial} {M J : ℝ}


theorem collapse (j : h.Runs F W) (hu : ∀ n, (Z n 0).1 = u) (hv : ∀ n, (W n 0).1 = u)
    (ha : 0 ≤ A) (hm : 0 ≤ M) (hb : 0 < B)
    (hn : ∀ᶠ n in atTop, h.value (F n) (Z n) ≠ h.value (F n) (W n))
    (hf : ∀ᶠ n in atTop, h.Faster (F n) (Z n) (W n) p A)
    (he : ∀ᶠ n in atTop, h.Resolves (F n) (Z n) (W n) p A M)
    (hl : ∀ᶠ n in atTop, h.MarginAt (F n) (Z n) (W n) p (P.L+A) c
      (B*h.gap (F n) (Z n) (W n)))
    (hk : ∀ᶠ n in atTop, h.MarginAt (F n) (Z n) (W n) p (P.finish w (F n)-A) c
      (B*h.gap (F n) (Z n) (W n))) : False := by
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), 12*D.inertia*r*(M*(3*‖p‖*B)) < 1 := by
    have hd : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hh := (hd.const_mul (12*D.inertia)).mul_const (M*(3*‖p‖*B))
    rw [mul_zero,zero_mul] at hh
    exact hh.eventually_lt_const zero_lt_one
  obtain ⟨r,hr',hr⟩ := (hr.and self_mem_nhdsWithin).exists
  change 0 < r at hr
  obtain ⟨s,hs,hx,hy⟩ := ((eventually_ge_atTop (A+1)).and
    ((i.nearing hu hr).and (j.nearing hv hr))).exists
  have hd := (i.gap_lim j).const_mul B
  rw [mul_zero] at hd
  suffices ∀ᶠ _ : ℕ in atTop, False from this.exists.choose_spec
  filter_upwards [i.long.eventually (P.long w (s+A+2)),hd.eventually_le_const zero_lt_one,
    hx,hy,hn,hf,he,hl,hk] with n ht hd hx hy hn hf he hl hk
  have hp : 0 < h.gap (F n) (Z n) (W n) := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hh := (i.frame n).gap_bound (j.frame n) _ ha hf he hl hk (mul_pos hb hp).le
    (by linarith only [hs,hd]) (by linarith only [ht,hd]) hx hy hr.le hm
  simp only [← mul_assoc] at hh hr'
  exact (mul_lt_of_lt_one_left hp hr').not_ge hh

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
