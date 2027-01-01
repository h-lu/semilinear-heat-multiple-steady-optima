module

public import HeatProof.FieldPrimitive

/-!
# The limiting wall slope and the equation up to the center
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {n m : ℕ} {ψ φ : ℝ → ℝ}
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}
variable {A B Z H₁ H₂ J : H (segment r R)} {F G I : U (segment r R)}
    {P : Problem (segment r R)} {hp : Model P}
    {D : Linearized (κ.problem R r β θ M η) A B}
variable {x Q : ℝ → ℝ}
variable {ρ e σ' τ : ℕ → ℝ} {σ ι : ℕ → ℕ} {U₁ U₂ V₁ V₂ : ℕ → ℝ → ℝ}

theorem equation_of_formula (hR : 0 < R) (hu : ContinuousOn u (Icc 0 R))
    (hf : ContinuousOn f (Icc 0 R))
    (he : ∀ t ∈ Ico 0 R, u t = u 0 + (t*b + acc (acc f) t)) :
    Equation 0 R u (fun t => b + acc f t) f := by
  have hv : Primitive 0 R (fun t => b + acc f t) f :=
    Primitive.integral (dt_cont_int hf) b
  have h := (acc_first (acc_first hf |>.continuous hR.le)).continuous hR.le
  have eq : EqOn u (fun t => u 0 + (t*b+acc (acc f) t)) (Ico 0 R) := fun _ ht => he _ ht
  have e := eq.of_subset_closure hu
    (continuousOn_const.add ((continuousOn_id.mul continuousOn_const).add h))
    Ico_subset_Icc_self (by rw [closure_Ico hR.ne])
  refine ⟨⟨dt_cont_int (hv.continuous hR.le),fun t ht => ?_⟩,hv⟩
  have hi := (dt_cont_int ((acc_first hf).continuous hR.le)).mono_measure (dt_mono le_rfl ht.2)
  rw [integral_add (integrable_const _) hi,integral_const,dt_univ ht.1,smul_eq_mul,sub_zero]
  exact e ht

theorem exterior_limit (hR : 0 < R) (hu : FieldLimit 0 R U₁ u) (hf : FieldLimit 0 R U₂ f)
    (he : ∀ t ∈ Ico 0 R, ∀ᶠ n in atTop, Equation 0 t (U₁ n) (V₁ n) (U₂ n)) :
    ∃ v, Equation 0 R u v f ∧ Tendsto (fun n => V₁ n 0) atTop (𝓝 (v 0)) := by
  have hi := (hf.accumulate hR.le).accumulate hR.le
  have eq (t : ℝ) (ht : t ∈ Ico 0 R) :
      Tendsto (fun n => t*V₁ n 0) atTop (𝓝 (u t-u 0-acc (acc f) t)) := by
    have h := (hu.atPoint t ⟨ht.1,ht.2.le⟩).sub (hu.atPoint 0 (left_mem_Icc.mpr hR.le))
    refine (h.sub (hi.atPoint t ⟨ht.1,ht.2.le⟩)).congr' ?_
    filter_upwards [he t ht] with n hn
    have hj := hn.formula ((hf.regular n).mono (Icc_subset_Icc_right ht.2.le))
      (right_mem_Icc.mpr ht.1)
    linarith only [hj]
  let b := (u (R/2)-u 0-acc (acc f) (R/2))/(R/2)
  have hb : Tendsto (fun n => V₁ n 0) atTop (𝓝 b) := by
    refine ((eq (R/2) ⟨by positivity,half_lt_self hR⟩).div_const (R/2)).congr' ?_
    exact Eventually.of_forall fun n => mul_div_cancel_left₀ _ (by positivity : R/2 ≠ 0)
  refine ⟨fun t => b+acc f t,equation_of_formula hR hu.cont hf.cont ?_,by simpa using hb⟩
  intro t ht
  linarith only [tendsto_nhds_unique (eq t ht) (hb.const_mul t)]

end HeatSelection.Cubic
