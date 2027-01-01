module

public import HeatProof.SecondSignal

/-!
# Uniform spatial convergence of normalized graph solutions
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


variable {x y : H g} {X Y : ℕ → H g}

/-- Convergence in essential supremum, with explicit bounds along the sequence. -/
def UniformH (X : ℕ → H g) (x : H g) : Prop :=
  ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ n, BoundedBy (X n - x) (c n)

theorem UniformH.strong (h : UniformH X x) : Tendsto X atTop (𝓝 x) := by
  obtain ⟨c,hc,h⟩ := h
  apply tendsto_sub_nhds_zero_iff.mp
  exact squeeze_zero_norm (fun n => (h n).norm_le)
    (by simpa only [zero_mul] using hc.mul_const ‖ones g‖)

theorem UniformH.eventual (h : UniformH X x) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, BoundedBy (X n - x) δ := by
  obtain ⟨c,hc,h⟩ := h
  exact (hc.eventually_le_const hd).mono fun n hn => (h n).mono hn

theorem uniform_green (hg : Allowed g) (hx : Tendsto X atTop (𝓝 x)) :
    UniformH (fun n => greenMap hg (X n)) (greenMap hg x) := by
  have hc := (tendsto_sub_nhds_zero_iff.mpr hx).norm.const_mul (21*nashFactor g)
  rw [norm_zero,mul_zero] at hc
  refine ⟨_,hc,fun n => ?_⟩
  rw [← map_sub]
  exact green_bound hg _

theorem UniformH.plus (h : UniformH X x) (h' : UniformH Y y) :
    UniformH (fun n => X n + Y n) (x+y) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,h'⟩ := h'
  refine ⟨_,by simpa only [add_zero] using hc.add hd,fun n => ?_⟩
  rw [add_sub_add_comm]
  filter_upwards [h n,h' n,Lp.coeFn_add (X n - x) (Y n - y)] with ξ ha hb he
  rw [he,Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

namespace Datum.AxisLimit
variable {D : Datum g} {w : ℕ → D.Well} {u : U g}

theorem uniform_costate (h : AxisLimit w u) :
    UniformH (fun n => (w n).R) (D.back (transfer D.hg u)) := by
  simp only [Well.R_eq]
  exact uniform_green D.hg h.load

theorem uniform_state (h : AxisLimit w u) :
    UniformH (fun n => (w n).A) (transfer D.hg u) := by
  have he : Tendsto (fun n => (w n).ε) atTop (𝓝 0) := h.small
  have hr := squeeze_zero_norm (f := fun n => (w n).ε • (w n).H₂)
    (a := fun n => (w n).ε * size g) (fun n => by
      rw [norm_smul_of_nonneg (w n).ep.le]
      exact mul_le_mul_of_nonneg_left (w n).H₂_norm (w n).ep.le)
    (by simpa only [zero_mul] using he.mul_const (size g))
  have hc := (((inject D.hg).continuous.tendsto _).comp h.ctrl).sub hr
  rw [sub_zero] at hc
  simpa only [map_sub,map_smul,Function.comp_apply,Well.a_repr,transfer,
    ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap] using
    uniform_green D.hg hc

end Datum.AxisLimit
end HeatSelection.Switch
