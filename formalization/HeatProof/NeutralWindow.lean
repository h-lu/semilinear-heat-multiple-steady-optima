module

public import HeatProof.VariationWindow

/-!
# Flattening of the stationary coordinate when the two endpoint values are small
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
variable {D : Datum g} {K T L U C R M a b s t r z l : ℝ} {w : D.Well}
    {X Y F : ℝ → E g} {S I : Set ℝ}

namespace Current
variable (j : Current D K)


structure Window (j : Current D K) (ε : ℝ) (X F : ℝ → E g) (s t M δ : ℝ) : Prop where
  var : Variation D K ε (Icc s t) X F
  order : s ≤ t
  limit : ∀ r ∈ Icc s t, ‖X r‖ ≤ M
  small : j.C*ε*M^2*(t-s) ≤ δ^2
  left : -(δ^2) ≤ j.B (X s)
  right : j.B (X t) ≤ δ^2

variable {δ : ℝ}

namespace Window
variable {j} (h : j.Window ε X F s t M δ)
include h

theorem nonneg : 0 ≤ j.C*ε*M^2 :=
  mul_nonneg (mul_nonneg j.pos.le (h.var.sector _ (left_mem_Icc.mpr h.order)).pos.le)
    (sq_nonneg M)

theorem sub (ha : a ∈ Icc s t) (hb : b ∈ Icc s t) :
    j.C*ε*M^2*(b-a) ≤ δ^2 :=
  (mul_le_mul_of_nonneg_left (by linarith only [ha.1,hb.2]) h.nonneg).trans h.small

theorem bound (hr : r ∈ Icc s t) : |j.B (X r)| ≤ 2*δ^2 := by
  apply abs_le.mpr
  constructor
  · have hh := j.mild h.var (Icc_subset_Icc_right hr.2) hr.1
      (fun _ h' => h.limit _ (Icc_subset_Icc_right hr.2 h'))
    linarith only [hh,h.left,h.sub (left_mem_Icc.mpr h.order) hr]
  have hh := j.mild h.var (Icc_subset_Icc_left hr.1) hr.2
    (fun _ h' => h.limit _ (Icc_subset_Icc_left hr.1 h'))
  linarith only [hh,h.right,h.sub hr (right_mem_Icc.mpr h.order)]

theorem drift (hr : r ∈ Icc s t) :
    (D.read (X r)-D.read (X s))^2 ≤ 4*δ^2*(t-s) := by
  have hi : Icc s r ⊆ Icc s t := Icc_subset_Icc_right hr.2
  apply (j.neutral h.var hi hr.1 (l := -(j.C*ε*M^2)) (by
    intro u hu
    have hp := (h.var.sector u (hi hu)).pos
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.limit _ (hi hu)) 2)
      (mul_nonneg j.pos.le hp.le)
    linarith only [hh,sq_nonneg ‖D.transverse (X u)‖])).trans
  exact mul_le_mul (by linarith only [h.sub (left_mem_Icc.mpr h.order) hr,h.left,
    (abs_le.mp (h.bound hr)).2]) (sub_le_sub_right hr.2 s) (sub_nonneg.mpr hr.1) (by positivity)

theorem pick (hd : 0 < δ) (hr : r ∈ Icc s t) (hh : s+δ ≤ r) :
    ∃ u ∈ Icc (r-δ) r, ‖D.transverse (X u)‖^2 ≤ 5*δ := by
  have ha : r-δ ∈ Icc s t := ⟨by linarith only [hh],by linarith only [hr.2,hd]⟩
  have hi := Icc_subset_Icc ha.1 hr.2
  obtain ⟨u,hu,he⟩ := j.average h.var hi (sub_le_self _ hd.le) (fun _ h' => h.limit _ (hi h'))
  refine ⟨u,hu,(mul_le_mul_iff_left₀ hd).mp ?_⟩
  linarith only [he,h.sub ha hr,(abs_le.mp (h.bound hr)).2,(abs_le.mp (h.bound ha)).1]

end Window
end Current

end Datum
end HeatSelection.Switch
