module

public import HeatProof.SecondLine

/-!
# From a failed tested frequency to the normalized second-order inequalities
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

theorem read_harmonic (hp : Model (κ.problem R r β θ M η)) (ha : Profile A F u v)
    (he : Harmonic D ν (inject hp.geometry G) (inject hp.geometry I) X Y) :
    ∃ x y p q, Wave G I ν (secQ u u) x y p q ∧
      read X =ᵐ[dt (-R) R] x ∧ read Y =ᵐ[dt (-R) R] y := by
  obtain ⟨x,p,hx,hX⟩ := read_dirichlet hp.geometry he.1
  obtain ⟨y,q,hy,hY⟩ := read_dirichlet hp.geometry he.2
  have hc := hx.cont (neg_le_self ha.positive.le)
  have hd := hy.cont (neg_le_self ha.positive.le)
  have hq : ContinuousOn (fun t => 3*u t^2) (Icc (-R) R) :=
    continuousOn_const.mul (ha.continuous.pow 2)
  rw [secQ_same]
  refine ⟨x,y,p,q,⟨⟨⟨hx.congr ?_,hx.left,hx.right⟩,hp.geometry,
    (hq.mul hc).sub (continuousOn_const.mul hd)⟩,
    ⟨⟨hy.congr ?_,hy.left,hy.right⟩,hp.geometry,(hq.mul hd).add (continuousOn_const.mul hc)⟩,
    fun t _ => by positivity⟩,hX,hY⟩
  · filter_upwards [read_sub (D.Q X-ν • Y) (inject hp.geometry G),
      read_sub (D.Q X) (ν • Y),read_Q D X,read_scale ν Y,
      read_inject hp.geometry G,ha.value,hX,hY] with t a b c d e f j k
    rw [a,b,c,d,e,f,j,k]
  filter_upwards [read_sub (D.Q Y+ν • X) (inject hp.geometry I),
    read_add (D.Q Y) (ν • X),read_Q D Y,read_scale ν X,
    read_inject hp.geometry I,ha.value,hX,hY] with t a b c d e f j k
  rw [a,b,c,d,e,f,j,k]

theorem harmonic_trial (hβ : 0 < β) (hr : Regime R r M η)
    (ho : Tied κ β θ M η A F) (ha : Profile A F u v)
    (hf : ¬StrictFrequency (κ.problem R r β θ M η) A) :
    Nonempty (Trial κ β θ M η A u u) := by
  have hp := κ.model hr.geom hβ θ M η
  obtain ⟨B,ht⟩ := ho.triple hp
  obtain ⟨D⟩ := ht.linearized hp
  obtain ⟨ν,G,I,X,Y,he,hn,hc⟩ := failed_scaled hp ht D hf
  obtain ⟨x,y,p,q,hw,hX,hY⟩ := read_harmonic hp ha he
  have hj : ContinuousOn (secondLoad u u x y) (Icc (-R) R) := by
    rw [secondLoad_same]
    exact (continuousOn_const.mul ha.continuous).mul
      ((hw.real.continuous.pow 2).add (hw.imag.continuous.pow 2))
  have h (Z : H (segment r R)) (hz : read Z =ᵐ[dt (-R) R] secondLoad u u x y) :
      1 ≤ 2*r*⟪Z,B⟫_ℝ := by
    apply form_floor hp _ hn hc
    rw [axis_ae]
    rw [secondLoad_same] at hz
    filter_upwards [ha.value,hX,hY,hz] with t h₁ h₂ h₃ h₄
    change read Z t = 6*read A t*(read X t^2+read Y t^2)
    rw [h₁,h₂,h₃,h₄]
  obtain ⟨J,j,l,hj',hv,hl⟩ := second_line hp hr ht D ha hj h
  exact ⟨G,I,ν,x,y,p,q,J,j,l,hw,hn,hj',hv,hl⟩

end HeatSelection.Cubic
