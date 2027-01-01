module

public import HeatProof.WindowExtraction

/-!
# Local uniform limits preserve the exact reaction, tracking and adjoint equations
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
namespace Datum.Params
variable {D : Datum g} (p : Params D) {S I : Set ℝ} {X Z : ℝ → E g} {x y : E g} {s t T K : ℝ}


theorem uniform_apply {A B C : Type} [MetricSpace A] [MetricSpace B] [MetricSpace C]
    {F : A × B → C} (hf : Continuous F) {U : ℕ → ℝ → B} {u : ℝ → B}
    {q : ℕ → A} {p : A} (hq : Tendsto q atTop (𝓝 p))
    (hs : IsCompact S) (hu : ContinuousOn u S) (hl : TendstoUniformlyOn U u atTop S) :
    TendstoUniformlyOn (fun n r => F (q n,U n r)) (fun r => F (p,u r)) atTop S := by
  have hh : TendstoUniformlyOn (fun n r => (q n,U n r)) (fun r => (p,u r)) atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp hq _ he,Metric.tendstoUniformlyOn_iff.mp hl _ he]
      with n hn hk r hr
    rw [Prod.dist_eq,dist_comm p]
    exact max_lt hn (hk _ hr)
  intro v hv
  have hc := hs.image_of_continuousOn (continuousOn_const (c := p) |>.prodMk hu)
  filter_upwards [hh _ (hc.uniformContinuousAt_of_continuousAt F (fun _ _ =>
    hf.continuousAt) hv)] with n hn r hr
  exact hn r hr ⟨r,hr,rfl⟩

def data := (p.ε,p.β,p.l)

def combined (D : Datum g) (z : (ℝ × ℝ × ℝ) × E g) :=
  (Params.mk (D := D) z.1.1 z.1.2.1 z.1.2.2).rhs z.2

theorem combined_cont (D : Datum g) : Continuous (combined D) := by
  have he := continuous_fst (X := ℝ) (Y := ℝ × ℝ) |>.comp
    (continuous_fst (Y := E g))
  have hb := (continuous_fst.comp (continuous_snd (Y := ℝ × ℝ) (X := ℝ))).comp
    (continuous_fst (Y := E g))
  have hl := (continuous_snd.comp (continuous_snd (Y := ℝ × ℝ) (X := ℝ))).comp
    (continuous_fst (Y := E g))
  have hy := (continuous_fst (X := H g) (Y := H g)).comp
    (continuous_snd (X := ℝ × ℝ × ℝ))
  have hr := (continuous_snd (X := H g) (Y := H g)).comp
    (continuous_snd (X := ℝ × ℝ × ℝ))
  have hw := ((hl.smul (D.mulN.continuous.comp
    ((slope_lip.continuous_compLp slope_zero).comp hy))).sub
      (hb.smul ((outside g).continuous.comp hy))).sub (he.smul (mult_cont.comp continuous_snd))
  exact (D.ref.continuous.comp continuous_snd).add
    ((he.smul (shape_cont.comp hy)).neg.prodMk
      (((continuous_const (y := D.threshold)).smul (D.mulN.continuous.comp hy)).sub hw))

variable {p} {q : ℕ → Params D} {U : ℕ → ℝ → E g}

theorem Motion.limit (hq : Tendsto (fun n => (q n).data) atTop (𝓝 p.data))
    (hs : IsCompact S) (h : ∀ᶠ n in atTop, (q n).Motion S (U n))
    (hl : TendstoUniformlyOn U X atTop S) : p.Motion S X :=
  by
    have hc : ContinuousOn X S := hl.continuousOn (h.mono (fun _ hh => hh.cont)).frequently
    have hu := uniform_apply (combined_cont D) hq hs hc hl
    change TendstoUniformlyOn (fun n => (q n).rhs ∘ U n) (p.rhs ∘ X) atTop S at hu
    exact Arc.limit (V := 0) D.hg (h.mono fun _ hh => hh.arc) hl hu

end Datum.Params
end HeatSelection.Switch
