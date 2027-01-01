module

public import HeatProof.ArcEndpoints

/-!
# The integrated heat equation up to the initial trace
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

variable {x : H g} {y z w v l : Path g}


def IntegralHeat (S : Set ℝ) (y w : Path g) : Prop :=
  ContinuousOn y S ∧ ContinuousOn w S ∧
  ∀ ⦃s t : ℝ⦄, Icc s t ⊆ S → s ≤ t →
    Dirichlet (∫ r in s..t, y r) (y t-y s-∫ r in s..t, w r)

theorem dirichlet_average (hg : Allowed g) (hv : Derivatives s t y v l)
    (ht : s ≤ t) (hw : Integrable w (dt s t)) (he : ∀ᵐ r ∂dt s t, v r = l r + w r) :
    Dirichlet (∫ r in s..t, y r) (y t-y s-∫ r in s..t, w r) := by
  have hi := (hv.2.1.integrable (by norm_num))
  have hx : (fun r => poisson hg (-l r)) =ᵐ[dt s t] y :=
    hv.2.2.2.mono fun _ h => h.inverse hg
  have hp := hv.primitive.sub_eq_integral (right_mem_Icc.mpr ht) (left_mem_Icc.mpr ht)
  simp only [← dt_integral ht] at hp ⊢
  rw [hp,integral_congr_ae he,integral_add hi hw,add_sub_cancel_right,← integral_congr_ae hx,
    (poisson hg).integral_comp_comm (φ := fun r => -l r) hi.neg,integral_neg]
  simpa only [neg_neg] using poisson_spec hg (-(∫ r, l r ∂dt s t))

theorem integrated (hg : Allowed g) (hy : LinearHeat t x w y)
    (hw : ContinuousOn w (Icc 0 t)) : IntegralHeat (Icc 0 t) y w := by
  refine ⟨hy.continuous,hw,?_⟩
  intro a b hs ht
  rcases ht.eq_or_lt with rfl | hl
  · simp only [intervalIntegral.integral_same,sub_self]
    exact Dirichlet.zero _
  obtain ⟨u,v,h,hu,hv⟩ := inner_cuts hl
  have hu' (n) : u n ∈ Icc a b := ⟨(h n).1.le,((h n).2.1.trans (h n).2.2).le⟩
  have hv' (n) : v n ∈ Icc a b := ⟨((h n).1.trans (h n).2.1).le,(h n).2.2.le⟩
  have hi (n) : a ≤ u n ∧ u n ≤ v n ∧ v n ≤ b :=
    ⟨(hu' n).1,(h n).2.1.le,(hv' n).2⟩
  have hy' := hy.continuous.mono hs
  have hp := int_between hy'.integrableOn_Icc ht hi hu hv
  have hf := int_between (hw.mono hs).integrableOn_Icc ht hi hu hv
  have hd := ((end_right hy' ht hv' hv).sub (end_left hy' ht hu' hu)).sub hf
  have hm := (poisson hg).continuous.continuousAt.tendsto.comp hd.neg
  have he : poisson hg (-(y b-y a-∫ r in a..b, w r)) = ∫ r in a..b, y r := by
    apply tendsto_nhds_unique (hm.congr' _) hp
    filter_upwards with n
    have h₀ := (hs (left_mem_Icc.mpr ht)).1.trans_lt (h n).1
    have hb := (hs (hv' n)).2
    obtain ⟨p,q,hq,he⟩ := hy.strong (u n) h₀ ((h n).2.1.trans_le hb)
    exact (dirichlet_average hg (hq.restrict le_rfl hb) (hi n).2.1
      ((hy.forcing.integrable (by norm_num)).mono_measure (dt_mono h₀.le hb))
      (ae_mono (dt_mono le_rfl hb) he)).inverse hg
  rw [← he]
  simpa only [neg_neg] using poisson_spec hg (-(y b-y a-∫ r in a..b, w r))

end Spectral
end HeatSelection.Switch
