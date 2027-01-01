module

public import HeatProof.LoopFloor

/-!
# Choice of amplitude and size of the return error
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T r μ η C δ R S K B L : ℝ}
    {y z p v q h l : Path g} {u : Input g} {w : Representative g} {c : U g}
    {D : Linearized P a b} {hp : Model P}
variable {N A J d ε τ U : ℝ} {F : Path g} {V : Input g}

variable {α κ : ℝ} {X Y G : Path g} {hg : Allowed g}

variable {ρ θ E : ℝ}
variable {M ν : ℝ}

theorem eventually_linear_lt (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), C*ε < δ := by
  have h : Tendsto (fun ε : ℝ => C*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul C
  exact h.eventually_lt_const hδ

theorem small_amplitude (hδ : 0 < δ) (hθ : 0 < θ) (hA : 0 < A)
    (K M J C : ℝ) : ∃ ε : ℝ,
      0 < ε ∧ ε ≤ 1 ∧ K*ε < δ ∧ K*ε*M < δ ∧ J*ε^2 ≤ ε*A ∧
      2*(J*ε^2) ≤ θ*(ε*A) ∧ C*ε^3 ≤ θ*(ε*A)^2 := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1 ∧ K*ε < δ ∧ (K*M)*ε < δ ∧
      J*ε < A ∧ (2*J)*ε < θ*A ∧ C*ε < θ*A^2 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
      eventually_linear_lt K hδ,eventually_linear_lt (K*M) hδ,eventually_linear_lt J hA,
      eventually_linear_lt (2*J) (mul_pos hθ hA),
      eventually_linear_lt C (mul_pos hθ (sq_pos_of_pos hA))] with ε h₀ h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨ε,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.exists
  refine ⟨ε,h₀,h₁.le,h₂,by rwa [mul_right_comm],?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h₄.le h₀.le]
  · linarith only [mul_le_mul_of_nonneg_right h₅.le h₀.le]
  linarith only [mul_le_mul_of_nonneg_right h₆.le (sq_nonneg ε)]

theorem wave_return {X Y : H g} (hw : WavePeriod ν τ) (hτ : 0 < τ)
    (he : ∀ t ∈ Icc 0 (2*τ), ‖y t-a-ε • wave ν X Y t‖ ≤ J*ε^2)
    (hε : 0 < ε) (hi : J*ε^2 ≤ ε*(‖X‖/2)) :
    ε*(‖X‖/2) ≤ ‖y 0-a‖ ∧
      ∀ t ∈ Icc 0 τ, dist (y (τ+t)) (y t) ≤ 2*(J*ε^2) := by
  have h₀ := (he 0 (left_mem_Icc.mpr (by positivity))).trans hi
  rw [wave_zero] at h₀
  constructor
  · have h := norm_le_insert' (ε • X) (y 0-a)
    rw [norm_sub_rev (ε • X) (y 0-a),norm_smul,Real.norm_of_nonneg hε.le] at h
    linarith only [h,h₀]
  intro t ht
  have h₁ := he t ⟨ht.1,by linarith only [ht.2,hτ]⟩
  have h₂ := he (τ+t) ⟨add_nonneg hτ.le ht.1,by linarith only [ht.2]⟩
  rw [show wave ν X Y (τ+t) = wave ν X Y t by rw [add_comm]; exact hw.wave X Y t] at h₂
  have h := norm_sub_le (y (τ+t)-a-ε • wave ν X Y t) (y t-a-ε • wave ν X Y t)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h
  rw [dist_eq_norm,two_mul]
  exact h.trans (add_le_add h₂ h₁)

end HeatSelection
