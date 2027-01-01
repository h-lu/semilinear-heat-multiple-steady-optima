module

public import HeatProof.SingleRate

/-!
# Exact tests for every datum on the prescribed initial ball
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
open Prepared
namespace Oriented
variable {K₀ A B s t c r : ℝ} {u v : H g} {P : Settings D (enlarged K₀)}
    (o : P.Oriented A w)


theorem regimes (hk : 0 < K₀) (hs : o.h.Shear P.tolerance)
    {W : H g → ℝ} (hl : ValueLimit w.task W) (hu : BoundedBy u K₀) :
    Regimes w.task W w.tuning u (o.mark hk true (recenter u)) (o.mark hk false (recenter u)) := by
  have hb := hu.mono (admitted hk).le
  have he := o.zero_price hl hb
  have hi := o.strict_score hl o.a_bound (admitted hk) hu
  have ht := o.tie hl o.a_bound (admitted hk) hu
  rw [he] at hi ht
  have hm : mean u = o.mark hk false (recenter u) ↔ o.sigma u = 0 := o.mean_eq hk hu false
  refine ⟨o.unique hb hs,he,he.ge.trans (hl.price_le w.model _ o.critical_a),
    hi.trans (o.attainment hl (admitted hk) hu).symm,ht.trans (o.mean_le hk hu true).symm,
    fun hlt => ⟨o.stays hb (hi.mp hlt),?_⟩,fun heq => o.switching hk hu (ht.mp heq),?_,?_⟩
  · rw [if_congr hm rfl rfl]
    exact o.single_rate hl hb (hi.mp hlt)
  · change u = w.a → _
    rintro rfl
    exact o.initial_a hk hu
  rintro rfl
  exact o.initial_zero hk

theorem selection (hk : 0 < K₀) (hs : o.h.Shear P.tolerance) :
    Selection w.task w.tuning K₀ w.ε (graphMin P) (graphMax P A) := by
  obtain ⟨W,hl⟩ := w.model.has_correction
  exact ⟨W,o.mark hk true,o.mark hk false,hl.correction w.model,o.graphs hk,
    fun u hu => ⟨recenter u,recentered D.hg hu,recenter_ae u,o.regimes hk hs hl hu⟩,
    o.initial_attains hk,o.initial_switch⟩

end Oriented

end Settings

end Datum
end HeatSelection.Switch
