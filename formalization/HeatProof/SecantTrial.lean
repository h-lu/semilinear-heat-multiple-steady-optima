module

public import HeatProof.SecantWave

/-!
# Two different nonzero minimizers would give a static obstruction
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

theorem secant_trial (hβ : 0 < β) (hr : Regime R r M η)
    (ho : Tied κ β θ M η A F) (ha : Profile A F u v)
    (hy : Tied κ β θ M η Y I) (hw : Profile Y I w h) (hne : I ≠ F) :
    ∃ L : Trial κ β θ M η A u w, L.ν = 0 ∧ L.y = 0 ∧ L.q = 0 := by
  have hp := κ.model hr.geom hβ θ M η
  obtain ⟨B,ht⟩ := ho.triple hp
  obtain ⟨D⟩ := ht.linearized hp
  let d := amount (I-F)
  have hd : 0 < d := amount_pos hr.radius (sub_ne_zero.mpr hne)
  let x t := d⁻¹*(w t-u t)
  have he := secant_wave ha hw d⁻¹
  have hj : ContinuousOn (secondLoad u w x 0) (Icc (-R) R) := by
    rw [secondLoad_zero]
    exact (continuousOn_const.mul ((continuousOn_const.mul ha.continuous).add hw.continuous)).mul
      (he.real.continuous.pow 2)
  have hz (Z : H (segment r R)) (hz : read Z =ᵐ[dt (-R) R] secondLoad u w x 0) :
      1 ≤ 2*r*⟪Z,B⟫_ℝ := by
    apply secant_floor hp ht hy.optimal D hd rfl
    rw [axis_ae]
    rw [secondLoad_zero] at hz
    filter_upwards [ha.value,hw.value,read_sub Y A,read_scale d⁻¹ (Y-A),hz]
      with t a b c e f
    change read Z t = 2*(2*read A t+read Y t)*(read (d⁻¹ • (Y-A) : H (segment r R)) t)^2
    rw [f,e,c,b,a]
  obtain ⟨J,j,l,hj',hv,hl⟩ := second_line hp hr ht D ha hj hz
  have hn : amount (d⁻¹ • (I-F) : U (segment r R))^2+
      amount (0 : U (segment r R))^2 = 1 := by
    rw [unit_amount rfl hd]
    simp [amount]
  exact ⟨⟨_,_,_,_,_,_,_,J,j,l,he,hn,hj',hv,hl⟩,rfl,rfl,rfl⟩

end HeatSelection.Cubic
