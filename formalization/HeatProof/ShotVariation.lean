module

public import HeatProof.BoundaryCurrent

/-!
# Differences of finite Hamiltonian trajectories on independently translated intervals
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
variable {D : Datum g} {K T L U C R M a b s t r z l : ℝ} {w : D.Well}
    {X Y F : ℝ → E g} {S I : Set ℝ}


structure Variation (D : Datum g) (K ε : ℝ) (S : Set ℝ) (X F : ℝ → E g) : Prop where
  arc : Arc D.ref S X F
  sector : ∀ t ∈ S, Sector (Well.span D K) ε (X t) (F t)

theorem Well.Shot.variation (h : w.Shot K T X) (k : w.Shot K U Y)
    (hw : w.Slim) (hx : ∀ t ∈ S, a+t ∈ Icc 0 T) (hy : ∀ t ∈ S, b+t ∈ Icc 0 U) (z : ℝ) :
    ∃ F, Variation D K w.ε S (fun t => z • (X (a+t)-Y (b+t))) F := by
  have hi : S ⊆ (fun t => a+t) ⁻¹' Icc 0 T := fun _ ht => hx _ ht
  have hj : S ⊆ (fun t => b+t) ⁻¹' Icc 0 U := fun _ ht => hy _ ht
  exact ⟨_,((((h.motion.ref.shift a).mono hi).sub
    ((k.motion.ref.shift b).mono hj)).smul z),fun t ht =>
      (k.sector hw (hy t ht) (X (a+t))).scale z⟩

namespace Variation
variable (h : Variation D K ε S X F)
include h

theorem mono (hi : I ⊆ S) : Variation D K ε I X F :=
  ⟨h.arc.mono hi,fun t ht => h.sector t (hi ht)⟩

theorem cont : ContinuousOn X S := h.arc.cont

theorem test (hi : Icc s t ⊆ S) (ht : s ≤ t) (B : Form g)
    (hl : ∀ ⦃r y⦄, r ∈ Icc s t → Graph D.ref (X r) (y-F r) →
      l ≤ rateForm B (X r) y + z*D.read y) :
    l*(t-s) ≤ B (X t) (X t)-B (X s) (X s)+z*(D.read (X t)-D.read (X s)) := by
  let q := fun r => B (X r) (X r)+z*D.read (X r)-l*r
  have hc := h.cont.mono hi
  have hh : ContinuousOn q (Icc s t) :=
    (((B.continuous.comp_continuousOn hc).clm_apply hc).add
      (continuousOn_const.mul (D.read.continuous.comp_continuousOn hc))).sub
        (continuousOn_const.mul continuousOn_id)
  have hv : q s ≤ q t := by
    apply ac_le_on hh ht
    intro a b ha hab hb
    obtain ⟨v,hv,he⟩ := h.arc.strong D.hg hi ha hab hb
    have hr := D.read.lipschitzWith.comp_absolutelyContinuousOnInterval (hv.ac hab.le)
    have hw : ContDiff ℝ 1 (fun r => l*r) := by fun_prop
    have hq : AbsolutelyContinuousOnInterval q a b :=
      ((quadratic_ac B hv hab.le).add (hr.const_mul z)).sub
        hw.contDiffOn.absolutelyContinuousOnInterval
    apply ac_le hq hab.le
    filter_upwards [hv.hasDeriv hab.le,he,dt_ae_closed a b] with r hd hg h'
    have h₁ : HasDerivAt (fun r => B (X r) (X r)) (rateForm B (X r) (v r)) r :=
      ContinuousLinearMap.hasDerivAt_of_bilinear (fun _ => hd) (fun _ => hd)
    have h₂ := D.read.hasFDerivAt.comp_hasDerivAt r hd
    rw [show deriv q r = _ from ((h₁.add (h₂.const_mul z)).sub
      ((hasDerivAt_id' r).const_mul l)).deriv,mul_one]
    exact sub_nonneg.mpr (hl ⟨ha.le.trans h'.1,h'.2.trans hb.le⟩ hg)
  unfold q at hv
  linarith only [hv]

end Variation

end Datum
end HeatSelection.Switch
