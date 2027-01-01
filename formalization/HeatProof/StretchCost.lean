module

public import HeatProof.StretchPoint

/-!
# Integrating the variation with a strong trace and a free final state
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {p q w : Path g} {R K A : ℝ}
variable {d θ M L S : ℝ}

variable {hp : Model P} {l : Path g} {C N : ℝ}

theorem Stretched.cost_bound (hz : Stretched hp d T x u z)
    (hy : Heat P T x u y) (hv : StrongEquation P 0 T y (force hp.geometry u) v)
    (hb : Backward hp T y p q l) (ht : TaylorBound P R L)
    (hl : 0 ≤ L) (ha : 0 ≤ A) (hd : 1/2 ≤ d) (hd' : d ≤ 2)
    (hA : ∀ r ∈ Icc 0 T, BoundedBy (p r) A)
    (hc : ∀ r ∈ Icc 0 T, BoundedBy (y r) R) (hx : ∀ r ∈ Icc 0 T, BoundedBy (z r) R) :
    d * cost P T u z - cost P T u y ≤
      (d-1) * (cost P T u y + ∫ r, ⟪p r,v r⟫_ℝ ∂dt 0 T) +
      (P.β + 2*A*L + 1) * (∫ r, ‖z r-y r‖^2 ∂dt 0 T) +
      (d-1)^2 * (∫ r, ‖q r‖^2 ∂dt 0 T) := by
  have cp := hb.derivatives.primitive.continuous hy.1
  have cw := hz.continuous.sub hy.2.2.1
  have hY := hy.running_integrable hp
  have hZ := hp.track_integrable hy.2.1 hz.continuous
  have h₁ := (hY.sub hZ).const_mul d
  have h₂ := (dt_inner_integrable (dt_memLp cp 2) hv.mem).const_mul (d-1)
  have h₃ := (norm_sq_integrable (dt_memLp cw 2)).const_mul (P.β + 2*A*L + 1)
  have h₄ := (norm_sq_integrable hb.derivatives.1).const_mul ((d-1)^2)
  have hi := ((h₁.add h₂).add h₃).add h₄
  have hI := closed_trace_bound (q := fun r => ⟪p r,(z-y) r⟫_ℝ) (cp.inner cw) hi hy.1
    (fun s hs ht' => by
      obtain ⟨w,H₀,B,J,hw,he⟩ := hz.difference hv hs ht'
      have hp' := hb.derivatives.restrict hs.le (le_refl T)
      have hμ := dt_mono hs.le (le_refl T)
      rw [← hp'.primitive.inner_integral hw.primitive ht'.le]
      refine integral_mono_ae ((dt_inner_integrable ((dt_memLp cp 2).mono_measure hμ)
        hw.1).add (dt_inner_integrable hp'.1 ((dt_memLp cw 2).mono_measure hμ)))
        (hi.mono_measure hμ) ?_
      filter_upwards [hp'.2.2.2,hw.2.2.2,he,ae_mono hμ hb.equation,
        ae_mono hμ (dt_ae_closed 0 T)] with r h₅ h₆ h₇ h₈ h₉
      exact stretch_point hp ht hl ha (by linarith only [hd]) hd' (u r)
        (hc r h₉) (hx r h₉) h₇.2.1 h₇.1 (hA r h₉) h₈ h₅ h₆ h₇.2.2)
  rw [integral_add' ((h₁.add h₂).add h₃) h₄,integral_add' (h₁.add h₂) h₃,
    integral_add' h₁ h₂,integral_const_mul,integral_sub' hY hZ,integral_const_mul,
    integral_const_mul,integral_const_mul] at hI
  simp only [hb.terminal,inner_zero_left,Pi.sub_apply,hz.initial,
    hy.2.2.2.1,sub_self,inner_zero_right] at hI
  unfold cost
  linarith only [hI]

end HeatSelection
