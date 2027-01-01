module

public import HeatProof.IntervalLift

/-!
# Continuous Hilbert paths and their Bochner primitives from scalar coordinates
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

def Joint.lift (h : Joint R Y₀) (hR : 0 < R) (r : ℝ) : Path (segment r R) :=
  fun t => (lift_exists hR r).choose (h.path t)

theorem Joint.lift_cont (h : Joint R Y₀) (hR : 0 < R) (r : ℝ) :
    Continuous (h.lift hR r) :=
  (lift_exists hR r).choose.continuous.comp h.path.continuous

theorem Joint.lift_ae (h : Joint R Y₀) (hR : 0 < R) (r t : ℝ) :
    read (h.lift hR r t) =ᵐ[dt (-R) R] Y₀ t := by
  refine ((lift_exists hR r).choose_spec (h.path t)).trans ?_
  filter_upwards [dt_ae_closed (-R) R] with x hx
  rw [IccExtend_of_mem _ _ hx]
  rfl

theorem Joint.primitive (hy : Joint R Y₀) (hv : Joint R V₀) (hR : 0 < R) (r : ℝ)
    (hd : ∀ t, ∀ x ∈ Icc (-R) R, HasDerivAt (fun τ => Y₀ τ x) (V₀ t x) t)
    (hT : 0 ≤ T) : Primitive 0 T (hy.lift hR r) (hv.lift hR r) := by
  have hi : Integrable hv.path (dt 0 T) := hv.path.continuous.integrableOn_Icc
  refine ⟨(hv.lift_cont hR r).integrableOn_Icc,fun t ht => ?_⟩
  have hm := hi.mono_measure (dt_mono le_rfl ht.2)
  unfold lift
  rw [(lift_exists hR r).choose.integral_comp_comm hm,← map_add]
  apply congrArg
  apply ContinuousMap.ext
  intro x
  rw [ContinuousMap.add_apply,ContinuousMap.integral_apply hm]
  exact (Primitive.of_deriv_all (hv.temporal x.property) (fun t => hd t x x.property) hT).2 t ht

theorem Joint.pow (h : Joint R Y₀) (n : ℕ) : Joint R (fun t x => Y₀ t x^n) :=
  ContinuousOn.pow h n

theorem Joint.add (h : Joint R Y₀) (h' : Joint R V₀) : Joint R (fun t x => Y₀ t x+V₀ t x) :=
  ContinuousOn.add h h'

theorem Joint.sub (h : Joint R Y₀) (h' : Joint R V₀) : Joint R (fun t x => Y₀ t x-V₀ t x) :=
  ContinuousOn.sub h h'

theorem Joint.mul (h : Joint R Y₀) (h' : Joint R V₀) : Joint R (fun t x => Y₀ t x*V₀ t x) :=
  ContinuousOn.mul h h'

theorem Joint.neg_x (h : Joint R Y₀) : Joint R (fun t x => Y₀ t (-x)) := by
  apply h.comp (f := fun p : ℝ × ℝ => (p.1,-p.2)) (by fun_prop)
  intro p hp
  exact ⟨neg_le_neg hp.2,neg_le.mp hp.1⟩

theorem joint_space (R : ℝ) (hf : Continuous f) : Joint R (fun _ x => f x) :=
  (hf.comp continuous_snd).continuousOn

end HeatSelection.Cubic
