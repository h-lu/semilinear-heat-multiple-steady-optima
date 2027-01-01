module

public import HeatProof.WallEquation

/-!
# From continuous coordinates on the compact interval to the original state space
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {T D A E N : ℝ} {n m i k : ℕ} {U V : ℕ → ℝ → ℝ}
variable {κ : Kernels} {β : ℝ} {X Y : H (segment r R)}
    {Y₀ V₀ L₀ D₀ F₀ : ℝ → ℝ → ℝ}

abbrev SectionSpace (R : ℝ) := C(Icc (-R) R,ℝ)

theorem read_eq (h : read X =ᵐ[dt (-R) R] read Y) : X = Y := by
  exact Lp.ext ((axis_ae (r := r) (R := R) (P := fun ξ => X ξ = Y ξ)).mpr h)

theorem lift_exists (hR : 0 < R) (r : ℝ) :
    ∃ L : SectionSpace R →L[ℝ] H (segment r R), ∀ f,
      read (L f) =ᵐ[dt (-R) R] IccExtend (neg_le_self hR.le) f := by
  have hr := neg_le_self hR.le
  have hf (f : SectionSpace R) := read_exists r (R := R)
    (dt_memLp (show ContinuousOn (IccExtend hr f) (Icc (-R) R) from
      (f.continuous.comp continuous_projIcc).continuousOn) 2)
  choose A ha using hf
  let L : SectionSpace R →ₗ[ℝ] H (segment r R) :=
    { toFun := A
      map_add' := by
        intro f g
        apply read_eq
        filter_upwards [ha (f+g),read_add (A f) (A g),ha f,ha g] with x h₁ h₂ h₃ h₄
        rw [h₁,h₂,h₃,h₄]
        rfl
      map_smul' := by
        intro c f
        apply read_eq
        filter_upwards [ha (c • f),read_scale c (A f),ha f] with x h₁ h₂ h₃
        change read (A (c • f)) x = read (c • A f : H (segment r R)) x
        rw [h₁,h₂,h₃]
        rfl }
  have hb (f : SectionSpace R) : ‖L f‖ ≤ √(2*R)*‖f‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact read_norm_le hR (ha f) (fun t ht => by
      rw [IccExtend_of_mem hr f ht,← Real.norm_eq_abs]
      exact f.norm_coe_le_norm _)
  exact ⟨L.mkContinuous _ hb,ha⟩

def Joint (R : ℝ) (Y : ℝ → ℝ → ℝ) :=
  ContinuousOn (fun p : ℝ × ℝ => Y p.1 p.2) {p | p.2 ∈ Icc (-R) R}

theorem Joint.spatial (h : Joint R Y₀) (t : ℝ) :
    ContinuousOn (Y₀ t) (Icc (-R) R) :=
  h.comp (f := fun x => (t,x)) (by fun_prop) (fun _ hx => hx)

theorem Joint.temporal (h : Joint R Y₀) (hx : s ∈ Icc (-R) R) :
    Continuous (fun t => Y₀ t s) :=
  h.comp_continuous (f := fun t => (t,s)) (by fun_prop) (fun _ => hx)

def Joint.path (h : Joint R Y₀) : C(ℝ,SectionSpace R) :=
  ContinuousMap.curry ⟨fun p : ℝ × Icc (-R) R => Y₀ p.1 p.2,
    h.comp_continuous (f := fun p : ℝ × Icc (-R) R => (p.1,(p.2:ℝ))) (by fun_prop) (fun p => p.2.property)⟩

end HeatSelection.Cubic
