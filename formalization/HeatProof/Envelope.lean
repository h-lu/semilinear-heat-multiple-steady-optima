module

public import HeatProof.Potential

/-!
# Energy bounds for the Yosida equation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {ε : ℝ}

/-- Moreau energy, evaluated at the unique resolved state. -/
def envelope (hp : Model P) (he : 0 < ε) (x : H g) : ℝ :=
  ellipticEnergy P (resolve hp he x) (resolve_graph hp he x).choose +
    ε/2 * ‖yosida hp he x‖ ^ 2

theorem envelope_eq (hp : Model P) (he : 0 < ε) (x : H g) :
    ∃ h F, Dirichlet (resolve hp he x) h ∧ Reaction P (resolve hp he x) F ∧
      yosida hp he x = F-h ∧
      envelope hp he x = ellipticEnergy P (resolve hp he x) h + ε/2 * ‖yosida hp he x‖^2 := by
  obtain ⟨F,hd,hr,hF⟩ := (resolve_graph hp he x).choose_spec
  exact ⟨_,F,hd,hr,hF,rfl⟩

theorem envelope_support (hp : Model P) (he : 0 < ε) (x y : H g) :
    envelope hp he x + ⟪yosida hp he x,y-x⟫_ℝ ≤ envelope hp he y := by
  obtain ⟨h,F,hx,hF,hp',he'⟩ := envelope_eq hp he x
  obtain ⟨k,G,hy,hG,_,he''⟩ := envelope_eq hp he y
  have hs := elliptic_support hp hx hF hy hG
  rw [← hp'] at hs
  rw [he',he'',resolvent_diff hp he y x,inner_add_right,real_inner_smul_right,
    inner_sub_right (yosida hp he x) (yosida hp he y),real_inner_self_eq_norm_sq]
  have hc := mul_nonneg he.le (sq_nonneg ‖yosida hp he x-yosida hp he y‖)
  rw [norm_sub_sq_real] at hc
  linarith only [hs,hc]

theorem envelope_gradient (hp : Model P) (he : 0 < ε) (x : H g) :
    ∃ G, ZeroTrace (resolve hp he x) G ∧
    (∑ i, ‖G i‖ ^ 2) + ε * ‖yosida hp he x‖ ^ 2 ≤ 2 * envelope hp he x := by
  obtain ⟨h,F,hx,hF,_,hE⟩ := envelope_eq hp he x
  obtain ⟨G,D,hg,hd,heq⟩ := hx
  have hj : Jet (resolve hp he x) G D h := ⟨hg,hd,heq⟩
  refine ⟨G,hg,?_⟩
  rw [hj.green,hE,ellipticEnergy]
  have hi : 0 ≤ ∫ ξ, potential P (resolve hp he x ξ) ∂dx g :=
    integral_nonneg fun _ => hp.potential_nonneg _
  linarith only [hi]

theorem envelope_penalty (hp : Model P) (he : 0 < ε) (x : H g) :
    ε * ‖yosida hp he x‖ ^ 2 ≤ 2 * envelope hp he x := by
  obtain ⟨G,_,hb⟩ := envelope_gradient hp he x
  exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hb

theorem envelope_nonneg (hp : Model P) (he : 0 < ε) (x : H g) : 0 ≤ envelope hp he x := by
  have h := (mul_nonneg he.le (sq_nonneg _)).trans (envelope_penalty hp he x)
  linarith only [h]

theorem resolve_error (hp : Model P) (he : 0 < ε) (x : H g) :
    ‖x-resolve hp he x‖ ^ 2 ≤ 2*ε*envelope hp he x := by
  have h : x-resolve hp he x = ε • yosida hp he x :=
    sub_eq_iff_eq_add'.mpr (resolve_add hp he x).symm
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos he]
  linarith only [mul_le_mul_of_nonneg_left (envelope_penalty hp he x) he.le]

theorem envelope_le (hp : Model P) (he : 0 < ε) (x : H g) :
    envelope hp he x ≤ ⟪x,yosida hp he x⟫_ℝ := by
  obtain ⟨h,F,hx,hF,hq,hE⟩ := envelope_eq hp he x
  have hb := elliptic_energy_le hp hx hF
  rw [← hq] at hb
  have he' := congrArg (fun y => ⟪y,yosida hp he x⟫_ℝ) (resolve_add hp he x)
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at he'
  linarith only [hE,hb,he',mul_nonneg he.le (sq_nonneg ‖yosida hp he x‖)]

theorem envelope_zero (hp : Model P) (he : 0 < ε) : envelope hp he 0 = 0 :=
  le_antisymm ((envelope_le hp he 0).trans_eq (inner_zero_left _)) (envelope_nonneg hp he _)

theorem envelope_on_domain (hp : Model P) (he : 0 < ε) {a h F : H g}
    (hd : Dirichlet a h) (hr : Reaction P a F) :
    envelope hp he a ≤ ellipticEnergy P a h := by
  obtain ⟨k,G,hk,hG,hq,hE⟩ := envelope_eq hp he a
  have hb := elliptic_support hp hk hG hd hr
  rw [← hq,show a-resolve hp he a = ε • yosida hp he a from
      sub_eq_iff_eq_add'.mpr (resolve_add hp he a).symm,real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hb
  linarith only [hE,hb,mul_nonneg he.le (sq_nonneg ‖yosida hp he a‖)]

end HeatSelection
