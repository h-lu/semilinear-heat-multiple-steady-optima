module

public import HeatProof.GroundForm

/-!
# Order and strict positivity in the spatial Hilbert space
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


variable {x y : H g}

theorem positive_inner (hx : Positive x) (hy : Positive y) : 0 ≤ ⟪x,y⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hx,hy] with ξ ha hb
  rw [Real.inner_apply]
  exact mul_nonneg ha hb

theorem strict_inner (hx : Positive x) (hne : x ≠ 0) (hy : ∀ᵐ ξ ∂dx g, 0 < y ξ) :
    0 < ⟪x,y⟫_ℝ := by
  apply lt_of_le_of_ne (positive_inner hx (hy.mono fun _ h => h.le))
  intro he
  have hs : 0 ≤ᵐ[dx g] fun ξ => ⟪x ξ,y ξ⟫_ℝ := by
    filter_upwards [hx,hy] with ξ ha hb
    rw [Real.inner_apply]
    exact mul_nonneg ha hb.le
  rw [L2.inner_def] at he
  have ht := (integral_eq_zero_iff_of_nonneg_ae hs (L2.integrable_inner _ _)).mp he.symm
  apply hne
  apply Lp.ext
  filter_upwards [hy,ht,Lp.coeFn_zero ℝ 2 (dx g)] with ξ ha hb hh
  rw [Real.inner_apply,Pi.zero_apply] at hb
  exact ((mul_eq_zero.mp hb).resolve_right ha.ne').trans hh.symm

theorem green_ae (hg : Allowed g) (hx : Positive x) (he : x ≠ 0) :
    ∀ᵐ ξ ∂dx g, 0 < greenMap hg x ξ := by
  obtain ⟨f,hf⟩ := graph_values hg (green_graph hg x)
  filter_upwards [hf.ae,dx_ae g] with ξ ha hb using (green_pos hg hx he hf _ hb).trans_eq ha

theorem green_strict_mag (hg : Allowed g) (hx : ¬ Positive x) (hn : ¬ Positive (-x)) :
    ∀ᵐ ξ ∂dx g, 0 < (greenMap hg (magnitude x) - magnitude (greenMap hg x)) ξ := by
  have hp : Positive (magnitude x+x) := by
    filter_upwards [magnitude_ae x,Lp.coeFn_add (magnitude x) x] with ξ ha hb
    rw [hb,Pi.add_apply,ha]
    linarith only [neg_le_abs (x ξ)]
  have hm : Positive (magnitude x-x) := by
    filter_upwards [magnitude_ae x,Lp.coeFn_sub (magnitude x) x] with ξ ha hb
    rw [hb,Pi.sub_apply,ha]
    exact sub_nonneg.mpr (le_abs_self _)
  have hp' := green_ae hg hp (by
    intro he
    have h := magnitude_pos x
    rw [eq_neg_of_add_eq_zero_left he] at h
    exact hn h)
  have hm' := green_ae hg hm (by
    intro he
    have h := magnitude_pos x
    rw [sub_eq_zero.mp he] at h
    exact hx h)
  rw [map_add] at hp'
  rw [map_sub] at hm'
  filter_upwards [hp',hm',Lp.coeFn_add (greenMap hg (magnitude x)) (greenMap hg x),
    Lp.coeFn_sub (greenMap hg (magnitude x)) (greenMap hg x),magnitude_ae (greenMap hg x),
    Lp.coeFn_sub (greenMap hg (magnitude x)) (magnitude (greenMap hg x))]
    with ξ ha hb he hh hs ht
  rw [ht,Pi.sub_apply,hs,sub_pos,abs_lt]
  rw [he,Pi.add_apply] at ha
  rw [hh,Pi.sub_apply] at hb
  constructor <;> linarith only [ha,hb]

end HeatSelection.Switch
