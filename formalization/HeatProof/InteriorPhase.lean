module

public import HeatProof.OuterSpeed

/-!
# Uniform smallness in the interior of a low-energy central arc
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
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

namespace Leg
variable {h} {S I : Set ℝ} {z y : ℝ → Spectral.Phase} (l : h.Leg S z)
include l


variable {η c A R : ℝ}

theorem central_position (u : h.Flat η) (hc : 0 < c) (hw : w.d ≤ c/2) (ha : 0 < A)
    (hb : 1 < A*(c*pace m c)) (hi : Icc (t-A) (t+A) ⊆ S)
    (he : -hurdle m c ≤ h.energy (z t)) : |(z t).1| ≤ c := by
  have ht : t ∈ Icc (t-A) (t+A) := ⟨sub_le_self _ ha.le,le_add_of_nonneg_right ha.le⟩
  let f (r : ℝ) := A^2*(z r).1^2-(r-t)^2
  have hf : Continuous f := by
    have hh := l.cont
    unfold f
    fun_prop
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (t-A) (t+A)).Nonempty from ⟨t,ht⟩) hf.continuousOn
  have h₁ : A^2*(z t).1^2 ≤ A^2*(z r).1^2-(r-t)^2 := by simpa [f] using hm ht
  have h₂ : (z r).1^2 < 1 := by
    have hl := (l.pos_le (hi hr)).trans_lt h.extent_lt
    nlinarith only [abs_lt.mp hl]
  have h₃ : (r-t)^2 < A^2 := by
    linarith only [h₁,mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos ha),
      mul_nonneg (sq_nonneg A) (sq_nonneg (z t).1)]
  have hl : |r-t| < A := by
    by_contra! hh
    have hh' := pow_le_pow_left₀ ha.le hh 2
    rw [sq_abs] at hh'
    exact h₃.not_ge hh'
  have h' := Icc_mem_nhds (show t-A < r by linarith only [(abs_lt.mp hl).1])
    (show r < t+A by linarith only [(abs_lt.mp hl).2])
  have hd := (hm.isLocalMax h').hasDerivAt_eq_zero
    ((((l.qderiv r).pow 2).const_mul (A^2)).sub (((hasDerivAt_id' r).sub_const t).pow 2))
  have hu : A^2*((z r).1*(h.dynamics (z r)).1)=r-t := by
    norm_num at hd
    linarith only [hd]
  have hv : |(z t).1| ≤ |(z r).1| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ha)).mp
    linarith only [h₁,sq_nonneg (r-t)]
  by_contra! hn
  have hq := hn.le.trans hv
  have hs := u.outer_speed (l.inside r (hi hr)) hc hw hq
    (he.trans_eq (l.conserve (hi ht) (hi hr)))
  have hj := mul_le_mul hq hs (pace_pos _ hc).le (abs_nonneg _)
  have hy := congrArg abs hu
  rw [abs_mul,abs_of_nonneg (sq_nonneg A),abs_mul] at hy
  linarith only [hy,hl,mul_le_mul_of_nonneg_left hj (sq_nonneg A),
    mul_lt_mul_of_pos_left hb ha]

theorem central_small (u : h.Flat η) (hR : 0 < R) (hc : c = R/(2*ratio m))
    (hw : w.d ≤ c/2) (ha : 0 < A) (hb : 1 < A*(c*pace m c))
    (hi : Icc (t-A) (t+A) ⊆ S) (he : -hurdle m c ≤ h.energy (z t))
    (hh : h.energy (z t) ≤ D.inertia/4*(R/2)^2) : ‖z t‖ ≤ R := by
  subst c
  have hp := ratio_pos m
  exact u.quiet (l.inside t (hi ⟨sub_le_self _ ha.le,le_add_of_nonneg_right ha.le⟩))
    hR (l.central_position u (by positivity) hw ha hb hi he) hh

end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
