module

public import HeatProof.LinearHeat

/-!
# Domination by a nonnegative solution of the linear equation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {w : Input g} {z' : Path g} {a₀ : H g}

theorem Heat.upper_difference (hy : Heat P T x u y) (hz : Heat P T c w z) (hp : Model P)
    (h : LinearHeat T a₀ W z') (hpos : ∀ t ∈ Icc 0 T, Positive (z' t))
    (hx : ∀ᵐ ξ ∂dx g, x ξ - c ξ ≤ a₀ ξ)
    (hw : ∀ᵐ r ∂dt 0 T, ∀ᵐ ξ ∂dx g, force hp.geometry u r ξ - force hp.geometry w r ξ ≤ W r ξ) :
    ∀ᵐ ξ ∂dx g, y T ξ - z T ξ ≤ z' T ξ := by
  have h₀ : ∀ᵐ ξ ∂dx g, (y-z-z') 0 ξ ≤ 0 := by
    simp only [Pi.sub_apply,hy.2.2.2.1,hz.2.2.2.1,h.initial]
    filter_upwards [hx,Lp.coeFn_sub x c,Lp.coeFn_sub (x-c) a₀] with ξ hξ h₁ h₂
    simpa only [h₂,h₁,Pi.sub_apply,sub_nonpos] using hξ
  have h₁ : ∀ᵐ ξ ∂dx g, (y-z-z') T ξ ≤ 0 := by
    refine heat_upper hp.geometry le_rfl hy.1 ((hy.2.2.1.sub hz.2.2.1).sub h.continuous)
      h₀ (fun s hs ht => ?_)
    obtain ⟨v,l,F,hv,_,hv'⟩ := hy.balance hp.geometry hs ht le_rfl
    obtain ⟨p,m,G,hp',_,hp''⟩ := hz.balance hp.geometry hs ht le_rfl
    obtain ⟨q,n,hq,hq'⟩ := h.strong s hs ht
    refine ⟨v-p-q,l-m-n,(hv.sub hp').sub hq,?_⟩
    filter_upwards [hv',hp'',hq',dt_ae_closed s T,
      ae_mono (dt_mono hs.le (le_refl T)) hw] with r hrv hrp hrq hr hwr
    have he : (v-p-q) r - (l-m-n) r =
        force hp.geometry u r - force hp.geometry w r - W r - (F r - G r) := by
      rw [← hrv.2,← hrp.2]
      simp only [Pi.sub_apply,hrq]
      abel
    have hne : ∀ᵐ ξ ∂dx g, ((v-p-q) r - (l-m-n) r) ξ =
        force hp.geometry u r ξ - force hp.geometry w r ξ - W r ξ - (F r ξ - G r ξ) := by
      rw [he]
      filter_upwards [Lp.coeFn_sub (force hp.geometry u r) (force hp.geometry w r),
        Lp.coeFn_sub (force hp.geometry u r - force hp.geometry w r) (W r),
        Lp.coeFn_sub (F r) (G r),
        Lp.coeFn_sub (force hp.geometry u r - force hp.geometry w r - W r) (F r - G r)]
        with ξ ea eb ec ed
      simp only [ea,eb,ec,ed,Pi.sub_apply]
    filter_upwards [hpos r (Icc_subset_Icc hs.le le_rfl hr),hwr,hne,hrv.1,hrp.1,
      Lp.coeFn_sub (y r-z r) (z' r),Lp.coeFn_sub (y r) (z r),
      Lp.coeFn_sub ((v-p-q) r) ((l-m-n) r)] with ξ hξ hξw hξn hξF hξG h₁ h₂ h₃ hlt
    simp only [Pi.sub_apply,h₁,h₂] at hlt
    rw [h₃,Pi.sub_apply,hξF,hξG] at hξn
    have hm := hp.mono (show z r ξ ≤ y r ξ by linarith only [hξ,hlt])
    exact sub_nonpos.mp (hξn.le.trans (sub_nonpos.mpr
      ((sub_nonpos.mpr hξw).trans (sub_nonneg.mpr hm))))
  filter_upwards [h₁,Lp.coeFn_sub (y T-z T) (z' T),Lp.coeFn_sub (y T) (z T)] with ξ hξ h₂ h₃
  simpa only [Pi.sub_apply,h₂,h₃,sub_nonpos] using hξ

theorem Heat.dominated (hy : Heat P T x u y) (hp : Model P)
    (hz : Heat (pureHeat g) T (magnitude x) (magnitude ∘ u) z) :
    ∀ᵐ ξ ∂dx g, |y T ξ| ≤ z T ξ := by
  have h := hz.linear hp.geometry
  rw [force_abs] at h
  have hpos := h.positive hp.geometry (magnitude_pos _)
    (Eventually.of_forall fun _ => magnitude_pos _)
  have h₀ := (Steady.zero hp).heat hp.geometry hy.1
  have hzero : force hp.geometry (fun _ => 0) = 0 := funext fun _ => map_zero _
  have h₁ := hy.upper_difference h₀ hp h hpos (by
    filter_upwards [magnitude_ae x,Lp.coeFn_zero ℝ 2 (dx g)] with ξ h₁ h₂
    simpa only [h₁,h₂,Pi.zero_apply,sub_zero] using le_abs_self (x ξ)) (by
    rw [hzero]
    refine Eventually.of_forall fun r => ?_
    filter_upwards [magnitude_ae (force hp.geometry u r),Lp.coeFn_zero ℝ 2 (dx g)] with ξ h₁ h₂
    simpa only [Function.comp_apply,h₁,h₂,Pi.zero_apply,sub_zero] using le_abs_self (force hp.geometry u r ξ))
  have h₂ := h₀.upper_difference hy hp h hpos (by
    filter_upwards [magnitude_ae x,Lp.coeFn_zero ℝ 2 (dx g)] with ξ h₁ h₂
    simpa only [h₁,h₂,Pi.zero_apply,zero_sub] using neg_le_abs (x ξ)) (by
    rw [hzero]
    refine Eventually.of_forall fun r => ?_
    filter_upwards [magnitude_ae (force hp.geometry u r),Lp.coeFn_zero ℝ 2 (dx g)] with ξ h₁ h₂
    simpa only [Function.comp_apply,h₁,h₂,Pi.zero_apply,zero_sub] using neg_le_abs (force hp.geometry u r ξ))
  filter_upwards [h₁,h₂,Lp.coeFn_zero ℝ 2 (dx g)] with ξ h₁ h₂ hξ
  simp only [hξ,Pi.zero_apply,sub_zero,zero_sub] at h₁ h₂
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

end HeatSelection
