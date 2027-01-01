module

public import HeatProof.HarmonicTrial

/-!
# Exact normalized equation for the difference of two stationary fields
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
variable {p₁ p₂ w₁ w₂ : ℝ → ℝ}

theorem Line.zero (hg : Allowed (segment r R)) :
    Line (0 : U (segment r R)) 0 0 0 := by
  have h : Primitive (-R) R (fun _ => (0:ℝ)) (fun _ => 0) :=
    ⟨integrable_const _,fun _ _ => by simp⟩
  refine ⟨⟨⟨h,h.congr ?_⟩,rfl,rfl⟩,hg,continuousOn_const⟩
  filter_upwards [applied_zero hg] with t ht
  simp [ht]

theorem unit_amount (h : amount F = d) (hd : 0 < d) :
    amount (d⁻¹ • F : U (segment r R)) = 1 := by
  rw [amount,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_left_comm,← amount,h,inv_mul_cancel₀ hd.ne']

theorem applied_diff (hg : Allowed (segment r R)) (c : ℝ) (I F : U (segment r R)) :
    applied (c • (I-F) : U (segment r R)) =ᵐ[dt (-R) R]
    fun t => c*(applied I t-applied F t) := by
  refine (read_inject hg _).symm.trans ?_
  rw [map_smul,map_sub]
  filter_upwards [read_scale c (inject hg I-inject hg F),read_sub (inject hg I) (inject hg F),
    read_inject hg I,read_inject hg F] with t a b e f
  rw [a,b,e,f]

theorem secant_wave (ha : Profile A F u v) (hw : Profile Y I w h) (c : ℝ) :
    Wave (c • (I-F)) 0 0 (secQ u w) (fun t => c*(w t-u t)) 0
      (fun t => c*(h t-v t)) 0 := by
  have hq : ContinuousOn (secQ u w) (Icc (-R) R) :=
    ((hw.continuous.pow 2).add (hw.continuous.mul ha.continuous)).add (ha.continuous.pow 2)
  have he := (hw.toEquation.sub ha.toEquation).scale c
  refine ⟨⟨⟨he.congr ?_,by simp [hw.left,ha.left],by simp [hw.right,ha.right]⟩,ha.geom,?_⟩,
    ?_,fun t _ => secant_pos _ _⟩
  · filter_upwards [applied_diff ha.geom c I F] with t ht
    rw [ht,secQ]
    ring
  · simp only [zero_mul,sub_zero]
    exact hq.mul (continuousOn_const.mul (hw.continuous.sub ha.continuous))
  simp only [Pi.zero_apply,mul_zero,zero_mul,add_zero]
  exact Line.zero ha.geom

end HeatSelection.Cubic
