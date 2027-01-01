module

public import HeatProof.LinearLoop

/-!
# Quadratic error after subtraction of the periodic first variation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T R M C B J K L ε δ ν : ℝ}
    {u v : U g} {V : Input g} {y z w p q h l F : Path g}
    {D : Linearized P a b} {hp : Model P}

theorem TaylorBound.field (ht : TaylorBound P R L) (D : Linearized P a b)
    (ha : BoundedBy a R) (hx : BoundedBy x R) (hL : 0 ≤ L) (hd : BoundedBy (x-a) δ)
    {A G : H g} (hA : Reaction P a A) (hG : Reaction P x G) :
    ‖D.Q (x-a)-(G-A)‖ ≤ L * δ^2 * ‖ones g‖ := by
  suffices h : BoundedBy (D.Q (x-a)-(G-A)) (L*δ^2) from h.norm_le
  filter_upwards [ha,hx,hd,hA,hG,Lp.coeFn_sub x a,Lp.coeFn_sub G A,D.potential (x-a),
    Lp.coeFn_sub (D.Q (x-a)) (G-A)] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  rw [h₉,Pi.sub_apply,h₈,h₇,Pi.sub_apply,h₄,h₅,abs_sub_comm,h₆,Pi.sub_apply]
  rw [h₆,Pi.sub_apply] at h₃
  exact (ht _ _ h₁ h₂).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₃ 2) hL)

theorem Steady.loop_error (ha : Steady P a u) (hp : Model P)
    (hw : LinearLoop hp.geometry D T V w) (hy : Loop P T (affineInput u V ε) y)
    (ha' : BoundedBy a R) 
    (hb : ∀ t ∈ Icc 0 T, BoundedBy (y t) R ∧ BoundedBy (y t-a) (K*ε))
    (hl : TaylorBound P R L) (hL : 0 ≤ L) :
    ∀ t ∈ Icc 0 T, ‖y t-a-ε • w t‖ ≤ (L*K^2*‖ones g‖/gap g)*ε^2 := by
  obtain ⟨p,h,F,hd,_,he⟩ := hy.balance hp
  obtain ⟨z,A,hz,hA,h₀⟩ := (steady_iff_drift hp.geometry).mp ha
  obtain ⟨hw',q,l,hq,hl'⟩ := hw
  have hx := (hd.sub (hz.frozen 0 T)).sub (hq.scale ε)
  rw [sub_zero] at hx
  have hm : 0 ≤ L * (K*ε)^2 * ‖ones g‖ := by positivity
  rw [show L*K^2*‖ones g‖/gap g*ε^2 = L*(K*ε)^2*‖ones g‖/gap g by ring]
  apply linear_period_bound hp D hy.1 hm hx
  · simp only [Pi.sub_apply,Pi.smul_apply,hy.2.2,hw']
  filter_upwards [he,hl',dt_ae_closed 0 T] with r hr h₁ h₂
  convert hl.field D ha' (hb _ h₂).1 hL (hb _ h₂).2 hA hr.1 using 2
  have h₃ := hr.2
  rw [force,affineInput,map_add,map_smul,h₀,← h₁] at h₃
  simp only [Pi.sub_apply,Pi.smul_apply,map_sub,map_smul]
  rw [eq_sub_of_add_eq (show p r + (-h r + F r) = _ from
    (by rw [← add_assoc,← sub_eq_add_neg];exact h₃ : p r + (-h r + F r) =
       A-z+ε • (q r-l r+D.Q (w r)))),smul_add,smul_sub]
  abel

end HeatSelection
