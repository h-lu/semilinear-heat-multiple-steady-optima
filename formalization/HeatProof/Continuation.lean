module

public import HeatProof.MotionBounds

/-!
# Uniqueness after a shared interval of calibration
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R D E M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}

theorem Motion.initial (h : Motion hp s T y p) (h' : Motion hp s T z q)
    (hy : ∀ r ∈ Icc s T, BoundedBy (y r) R) (hz : ∀ r ∈ Icc s T, BoundedBy (z r) R)
    (hq : ∀ r ∈ Icc s T, BoundedBy (q r) A) (ht : s < T)
    (hx : y s = z s) (hb : p s = q s) :
    ∀ r ∈ Icc s T, y r = z r ∧ p r = q r := by
  obtain ⟨⟨v,l,F,hv,hF⟩,w,j,hw,hj⟩ := h
  obtain ⟨⟨v',l',F',hv',hF'⟩,w',j',hw',hj'⟩ := h'
  obtain ⟨B,hB⟩ := hp.reaction_lipschitz R
  obtain ⟨C,K,hC⟩ := hp.adjoint_lipschitz R A
  have hm : PairForces s T (y-z) (p-q) (v-v') (w-w') (l-l') (j-j')
      (2*(B^2+C^2+K^2+1)) := by
    filter_upwards [hF,hF',hj,hj',dt_ae_closed s T] with r h₁ h₂ h₃ h₄ hr
    have hc := hC (hy r hr) (hz r hr) (hq r hr) h₃ h₄
    have hf := pow_le_pow_left₀ (norm_nonneg _) (hB (hy r hr) (hz r hr) h₁.1 h₂.1) 2
    rw [mul_pow] at hf
    have he : (v r-v' r)-(l r-l' r) = -feedbackMap hp.geometry (p r-q r)-(F r-F' r) := by
      rw [map_sub,neg_sub,← neg_eq_iff_eq_neg.mpr h₁.2,← neg_eq_iff_eq_neg.mpr h₂.2]
      abel
    have hg := sub_norm_sq (-feedbackMap hp.geometry (p r-q r)) (F r-F' r)
    rw [norm_neg] at hg
    simp only [pairSq,Pi.sub_apply,he]
    have hn := sq_nonneg ‖y r-z r‖
    have hn' := sq_nonneg ‖p r-q r‖
    linarith only [hc,hf,hg,pow_le_pow_left₀ (norm_nonneg _)
      (feedbackMap_bound hp.geometry (p r-q r)) 2,hn,mul_nonneg (sq_nonneg K) hn,
      mul_nonneg (sq_nonneg B) hn',mul_nonneg (sq_nonneg C) hn']
  have he := hm.initial hp.geometry (hv.sub hv') (hw.sub hw') ht
    (sub_eq_zero.mpr hx) (sub_eq_zero.mpr hb)
  exact fun r hr => ⟨sub_eq_zero.mp (he r hr).1,sub_eq_zero.mp (he r hr).2⟩

theorem Calibrated.unique_after (h : Calibrated P W T x u y)
    (h' : Calibrated P W T x v z) (hp : Model P) (hl : ValueLimit P W)
    (hx : BoundedBy x R) (hR : 0 ≤ R)
    (hs : 0 < s) (hst : s < t) (ht : t < T)
    (hu : u =ᵐ[dt 0 s] v) : y t = z t := by
  obtain ⟨a,_,ha⟩ := h.state.max_state
  obtain ⟨b,_,hb⟩ := h'.state.max_state
  let S := max ‖y a‖ ‖z b‖
  have hS : 0 ≤ S := (norm_nonneg _).trans (le_max_left _ _)
  have hy := ha.mono (le_max_left _ ‖z b‖)
  have hz := hb.mono (le_max_right ‖y a‖ _)
  obtain ⟨M,hM,hm⟩ := hl.input_bound hp hS
  have h₁ := h.state.bounded hp hx.norm_le hx hR (hm hy h) hM
  have h₂ := h'.state.bounded hp hx.norm_le hx hR (hm hz h') hM
  obtain ⟨A,_,hh⟩ := hl.adjoint hp hR hS
  obtain ⟨p,hp',_,he⟩ := hh hx hy h (hs.trans hst) ht
  obtain ⟨q,hq,hA,he'⟩ := hh hx hz h' (hs.trans hst) ht
  have hs' := (hst.trans ht).le
  have hi := (h.state.restrict hp.geometry hs.le hs').unique
    (h'.state.restrict hp.geometry hs.le hs') hp hu
  have hj : EqOn p q (Icc 0 s) := by
    apply LocalAdjoint.unique hp (hp'.restrict hst.le (fun _ _ => rfl))
      (hq.restrict hst.le hi.symm) hs (fun r hr => h₁ r (Icc_subset_Icc le_rfl hs' hr))
    filter_upwards [hu,ae_mono (dt_mono le_rfl hst.le) he,ae_mono (dt_mono le_rfl hst.le) he']
      with r hr hr' hr''
    exact neg_injective (hr'.symm.trans (hr.trans hr''))
  have h₃ := hp'.motion hp (h.state.restrict hp.geometry (hs.trans hst).le ht.le) he hs hst
  have h₄ := hq.motion hp (h'.state.restrict hp.geometry (hs.trans hst).le ht.le) he' hs hst
  exact (h₃.initial h₄ (fun r hr => h₁ r (Icc_subset_Icc hs.le ht.le hr))
    (fun r hr => h₂ r (Icc_subset_Icc hs.le ht.le hr))
    (fun r hr => hA r (Icc_subset_Icc hs.le le_rfl hr)) hst
    (hi (right_mem_Icc.mpr hs.le)) (hj (right_mem_Icc.mpr hs.le))
    t (right_mem_Icc.mpr hst.le)).1

end HeatSelection
