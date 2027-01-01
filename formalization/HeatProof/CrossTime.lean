module

public import HeatProof.OneWell

/-!
# Cancellation of the time and Dirichlet cross terms for zero endpoint traces
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {s T ν : ℝ} {φ ψ : ℝ → ℝ} {y v h : Path g}

theorem Derivatives.orthogonal (hy : Derivatives s T y v h) (hg : Allowed g)
    (ht : s ≤ T) (hs : y s = 0) (hT : y T = 0) :
    (∫ t, ⟪v t,h t⟫_ℝ ∂dt s T) = 0 := by
  have hb : band s T (fun t => v t + h t) = band s T (fun t => v t - h t) := by
    ext1 η
    let ν := 2*Real.pi*η
    obtain ⟨hc,hs'⟩ := moment_velocity hy ht hs hT ν
    have he := (hy.moment hg (cw_cont ν)).symm_inner (hy.moment hg (sw_cont ν))
    rw [real_inner_comm _ (HeatSelection.moment s T (cw ν) h)] at he
    unfold band
    rw [moment_add (cw_cont _) hy.1 hy.2.1,moment_add (sw_cont _) hy.1 hy.2.1,
      moment_sub (cw_cont _) hy.1 hy.2.1,moment_sub (sw_cont _) hy.1 hy.2.1,
      norm_add_sq_real,norm_add_sq_real,norm_sub_sq_real,norm_sub_sq_real]
    simp only [show 2*Real.pi*η = ν from rfl,hc,hs',real_inner_smul_left,he]
    ring
  have h₁ := (parseval (show MemLp (fun t => v t + h t) 2 (dt s T) from hy.1.add hy.2.1)).2
  have h₂ := (parseval (show MemLp (fun t => v t - h t) 2 (dt s T) from hy.1.sub hy.2.1)).2
  rw [hb] at h₁
  have he : (∫ t, ‖v t+h t‖^2 - ‖v t-h t‖^2 ∂dt s T) = 0 := by
    rw [integral_sub (norm_sq_integrable (show MemLp (fun t => v t + h t) 2 (dt s T) from hy.1.add hy.2.1))
        (norm_sq_integrable (show MemLp (fun t => v t - h t) 2 (dt s T) from hy.1.sub hy.2.1)),← h₁,← h₂,sub_self]
  have hh (t : ℝ) : ‖v t+h t‖^2 - ‖v t-h t‖^2 = 4 * ⟪v t,h t⟫_ℝ := by
    rw [norm_add_sq_real,norm_sub_sq_real]
    ring
  simp only [hh,integral_const_mul] at he
  linarith only [he]

theorem Primitive.map (hy : Primitive s T y v) (L : H g →L[ℝ] H g) :
    Primitive s T (fun t => L (y t)) (fun t => L (v t)) := by
  refine ⟨L.integrable_comp hy.1,fun t ht => ?_⟩
  dsimp only
  rw [hy.2 t ht,map_add,L.integral_comp_comm (hy.1.mono_measure (dt_mono le_rfl ht.2))]

theorem Derivatives.symmetric (hy : Derivatives s T y v h)
    (ht : s ≤ T) (hs : y s = 0) (hT : y T = 0) {L : H g →L[ℝ] H g}
    (hl : ∀ x z, ⟪L x,z⟫_ℝ = ⟪x,L z⟫_ℝ) :
    (∫ t, ⟪v t,L (y t)⟫_ℝ ∂dt s T) = 0 := by
  have he := (hy.primitive.map L).inner_integral hy.primitive ht
  have he' (t : ℝ) : ⟪L (y t),v t⟫_ℝ + ⟪L (v t),y t⟫_ℝ = 2*⟪v t,L (y t)⟫_ℝ := by
    rw [real_inner_comm (v t) (L _),hl (v t),two_mul]
  simp only [he',integral_const_mul,hT,hs,map_zero,inner_zero_left] at he
  linarith only [he]

end HeatSelection
