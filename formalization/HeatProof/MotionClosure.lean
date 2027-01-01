module

public import HeatProof.ApproxBounds

/-!
# Passage to the linearized system on each interior interval
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ α : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L ε δ : ℝ}

variable {X Y V Q H₀ L₀ : ℕ → Path g} {d : ℕ → ℝ} {τ U A : ℝ}

theorem InteriorMotion.of_linear (hx : LinearHeat T (x 0) (linFPath hg D x p) x)
    (hp : LinearHeat T (backwards T p 0) (backwards T (linBPath D x p)) (backwards T p)) :
    InteriorMotion hg D T x p := by
  have hc := backwards_cont hp.continuous
  rw [backwards_invol] at hc
  refine ⟨hx.continuous,hc,?_⟩
  intro s t hs hst ht
  obtain ⟨v,h,hd,he⟩ := hx.interior hs hst ht.le
  obtain ⟨q,l,hd',he'⟩ := hp.backward hs.le hst ht
  rw [backwards_invol] at hd'
  refine ⟨_,_,_,_,hd,hd',?_⟩
  filter_upwards [he,he'] with r hr hr'
  simp only [backwards,sub_sub_cancel] at hr'
  rw [hr,hr']
  simp [linFPath,linBPath]

theorem motion_closure
    (hm : ∀ n, ApproxMotion hg D T (d n) (X n) (Y n) (V n) (Q n) (H₀ n) (L₀ n))
    (ht : 0 ≤ T) (hd : Tendsto d atTop (𝓝 0))
    (hx : ContinuousOn x (Icc 0 T)) (hp : ContinuousOn p (Icc 0 T))
    (hX : TendstoUniformlyOn X x atTop (Icc 0 T))
    (hY : TendstoUniformlyOn Y p atTop (Icc 0 T)) : InteriorMotion hg D T x p := by
  have hs n := (hm n).state.primitive.continuous ht
  have hb n := (hm n).costate.primitive.continuous ht
  have hf := (D.Q.uniformContinuous.comp_tendstoUniformlyOn hX).neg.sub
    ((feedbackMap hg).uniformContinuous.comp_tendstoUniformlyOn hY)
  have hg' := (D.Q.uniformContinuous.comp_tendstoUniformlyOn hY).neg.add
    (D.M.uniformContinuous.comp_tendstoUniformlyOn hX)
  refine InteriorMotion.of_linear ?_ ?_
  · exact LinearHeat.closed_error (W := fun n => V n - H₀ n)
      (Z := fun n => linFPath hg D (X n) (Y n)) hg ht
      (fun n => (hm n).state.linear ht) hX (fun n => linF_cont hg D (hs n) (hb n))
      (linF_cont hg D hx hp) hf (fun n => ((hm n).errors ht).1) hd
  apply LinearHeat.closed_error (W := fun n => backwards T (-Q n - L₀ n))
    (Z := fun n => backwards T (linBPath D (X n) (Y n))) hg ht
    (fun n => by rw [backwards_start]; exact (hm n).reverse ht) (uniform_reverse hY)
    (fun n => backwards_cont (linB_cont D (hs n) (hb n))) (backwards_cont (linB_cont D hx hp))
    (uniform_reverse hg') _ hd
  intro n
  change (∫ r, ‖backwards T ((-Q n - L₀ n) - linBPath D (X n) (Y n)) r‖^2 ∂dt 0 T) ≤ d n
  rw [reverse_sq]
  exact ((hm n).errors ht).2

end HeatSelection
