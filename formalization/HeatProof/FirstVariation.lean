module

public import HeatProof.Gradient

/-!
# A global first-order comparison on the bounded range of two feasible paths
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

variable {p q l w : Path g} {hp : Model P} {A N : ℝ}

theorem Backward.increment (hb : Backward hp T y p q l)
    (hy : Heat P T x u y) (hz : Heat P T c v z)
    (ht : TaylorBound P R L)
    (hA : ∀ r ∈ Icc 0 T, BoundedBy (p r) A)
    (hc : ∀ r ∈ Icc 0 T, BoundedBy (y r) R) (hx : ∀ r ∈ Icc 0 T, BoundedBy (z r) R) :
    cost P T v z - cost P T u y ≤ ⟪p 0,c-x⟫_ℝ +
      (∫ r, ⟪controlGradient hp.geometry u p r,v r-u r⟫_ℝ ∂dt 0 T) +
      (∫ r, ‖v r-u r‖^2 ∂dt 0 T)/2 +
      (P.β/2+A*L) * (∫ r, ‖z r-y r‖^2 ∂dt 0 T) := by
  have cp := hb.derivatives.primitive.continuous hy.1
  have cw := hz.2.2.1.sub hy.2.2.1
  have h₁ := dt_inner_integrable (gradient_mem hp.geometry hy.2.1 cp) (hz.2.1.sub hy.2.1)
  have h₂ := (norm_sq_integrable (hz.2.1.sub hy.2.1)).div_const 2
  have h₃ := (norm_sq_integrable (dt_memLp cw 2)).const_mul (P.β/2 + A*L)
  have h₄ := (hz.running_integrable hp).sub (hy.running_integrable hp)
  have hi := ((h₁.add h₂).add h₃).sub h₄
  have hI := closed_trace_bound (q := fun r => ⟪p r,(z-y) r⟫_ℝ) (cp.inner cw) hi hy.1
    (fun s hs ht' => by
      obtain ⟨w,H₀,B,J,hw,he⟩ := hz.variation hy hp hs ht'
      have hp' := hb.derivatives.restrict hs.le (le_refl T)
      have hμ := dt_mono hs.le (le_refl T)
      rw [← hp'.primitive.inner_integral hw.primitive ht'.le]
      refine integral_mono_ae ((dt_inner_integrable ((dt_memLp cp 2).mono_measure hμ)
        hw.1).add (dt_inner_integrable hp'.1 ((dt_memLp cw 2).mono_measure hμ)))
        (hi.mono_measure hμ) ?_
      filter_upwards [hp'.2.2.2,hw.2.2.2,he,ae_mono hμ hb.equation,
        ae_mono hμ (dt_ae_closed 0 T)] with r h₅ h₆ h₇ h₈ h₉
      simp only [h₇.2.2]
      exact gradient_point hp ht (u r) (v r) (hc r h₉) (hx r h₉)
        h₇.2.1 h₇.1 (hA r h₉) h₈ h₅ h₆)
  rw [integral_sub' ((h₁.add h₂).add h₃) h₄,integral_add' (h₁.add h₂) h₃,
    integral_add' h₁ h₂,integral_div,integral_const_mul,
    integral_sub' (hz.running_integrable hp) (hy.running_integrable hp)] at hI
  simp only [hb.terminal,inner_zero_left,Pi.sub_apply,hz.2.2.2.1,hy.2.2.2.1] at hI
  unfold cost
  linarith only [hI]

theorem Heat.gain_zero (hz : Heat P T x v z) (hy : Heat P T x u y) (hp : Model P) :
    gap g^2 * (∫ r, ‖z r-y r‖^2 ∂dt 0 T) ≤ ∫ r, ‖v r-u r‖^2 ∂dt 0 T := by
  have h := hz.dissipation hy hp (right_mem_Icc.mpr hy.1)
  rw [sub_self,norm_zero,show (0:ℝ)^2 = 0 by norm_num,zero_add] at h
  have h₁ := (le_div_iff₀ (gap_pos hp.geometry)).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans h)
  linarith only [h₁]

end HeatSelection
