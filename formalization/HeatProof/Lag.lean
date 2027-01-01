module

public import HeatProof.Stationarity

/-!
# Spatial smoothing at any positive lag up to one
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {p q w : Path g} {R K A : ℝ}
variable {M : ℝ}

namespace LinearHeat

theorem lag_upper (hy : LinearHeat T x W y) (hg : Allowed g) (ht : 0 < T)
    (ht' : T ≤ 1) (hm : ∀ᵐ r ∂dt 0 T, ‖W r‖ ≤ M) (hM : 0 ≤ M) :
    ∀ᵐ ξ ∂dx g, y T ξ ≤ nashFactor g * fourth T * (‖x‖/T+10*M) := by
  have hn := nashFactor_pos g
  have hf := fourth_nonneg T
  apply upper_of_pairing (by positivity)
  intro q hq
  obtain ⟨z,hz⟩ := free_exists hg ht.le q
  have h := hy.force_pair hz hg hq ht' hm hM
  have h₁ := hz.smoothing hg hq ht'
  have h₂ := (real_inner_le_norm x (z T)).trans
    (mul_le_mul_of_nonneg_left ((le_div_iff₀' ht).mpr h₁) (norm_nonneg _))
  refine h.trans ((add_le_add_left h₂ _).trans_eq ?_)
  ring

theorem lag_bound (hy : LinearHeat T x W y) (hg : Allowed g) (ht : 0 < T)
    (ht' : T ≤ 1) (hm : ∀ᵐ r ∂dt 0 T, ‖W r‖ ≤ M) (hM : 0 ≤ M) :
    BoundedBy (y T) (nashFactor g * fourth T * (‖x‖/T+10*M)) := by
  have hl := hy.neg.lag_upper hg ht ht' (M := M)
    (by simpa only [Pi.neg_apply,norm_neg]) hM
  filter_upwards [hl,hy.lag_upper hg ht ht' hm hM,Lp.coeFn_neg (y T)] with ξ h₁ h₂ h₃
  rw [Pi.neg_apply,h₃,Pi.neg_apply,norm_neg] at h₁
  exact abs_le.mpr ⟨neg_le.mp h₁,h₂⟩

theorem sub (hy : LinearHeat T x W y) (hz : LinearHeat T c F z) :
    LinearHeat T (x-c) (W-F) (y-z) := by
  refine ⟨hy.nonneg,hy.forcing.sub hz.forcing,hy.continuous.sub hz.continuous,
    congrArg₂ (· - ·) hy.initial hz.initial,?_⟩
  intro t ht ht'
  obtain ⟨v,h,hv,he⟩ := hy.strong t ht ht'
  obtain ⟨w,l,hw,he'⟩ := hz.strong t ht ht'
  refine ⟨v-w,h-l,hv.sub hw,?_⟩
  filter_upwards [he,he'] with r h₁ h₂
  simp only [Pi.sub_apply,h₁,h₂]
  abel

theorem part (hy : LinearHeat T x W y) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    LinearHeat (b-a) (y a) (offset a W) (offset a y) := by
  refine ⟨sub_nonneg.mpr hab,(hy.forcing.mono_measure (dt_mono ha hb)).comp_measurePreserving
    (dt_offset_zero a b),hy.continuous.comp (continuousOn_const.add continuousOn_id)
    (fun _ hr => Icc_subset_Icc ha hb (offset_range hab _ hr)),offset_zero _ _,?_⟩
  intro s hs ht
  have he := linear_balance_iff.mpr (hy.strong (a+s) (add_pos_of_nonneg_of_pos ha hs)
    (by linarith only [ht,hb]))
  exact linear_balance_iff.mp (Balance.translate (a := a)
    (he.restrict le_rfl (by linarith only [hb] : a+(b-a) ≤ T)))

end LinearHeat

end HeatSelection
