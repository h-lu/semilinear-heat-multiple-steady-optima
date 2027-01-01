module

public import HeatProof.NeutralWindow

/-!
# Pointwise recovery of the pair from its stationary coordinate and initial data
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


def cost (M L δ : ℝ) := 2*δ^2+j.C*(10*δ+16*δ^2*L*‖D.axisPair‖^2+4*M^2*δ)
def bias := 4*j.C*‖D.axisPair‖^2

theorem cost_small (M L : ℝ) {η : ℝ} (hp : 0 < η) :
    ∃ δ ∈ Ioc (0:ℝ) 1, j.cost M L δ ≤ η := by
  have hc : Continuous (j.cost M L) := by unfold cost;fun_prop
  have he : Tendsto (j.cost M L) (𝓝[>] 0) (𝓝 0) := by
    simpa only [cost,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul,
      add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  exact ((eventually_mem_set.mpr (Ioc_mem_nhdsGT one_pos)).and (he.eventually_le_const hp)).exists

variable {δ : ℝ}

namespace Window
variable {j} (h : j.Window ε X F s t M δ)
include h

theorem estimate (hd : 0 < δ) (hr : r ∈ Icc s t) (hz : 0 ≤ z)
    (hh : s+δ ≤ r ∨ ‖(X s).1‖^2 ≤ z) :
    ‖X r‖^2 ≤ j.cost M (t-s) δ + j.C*z + j.bias*(D.read (X s))^2 := by
  have hc := j.pos
  have hl := sub_nonneg.mpr h.order
  let P := ‖D.axisPair‖^2
  have hp : 0 ≤ P := sq_nonneg _
  have he : ‖(X r).1‖^2 ≤ 10*δ+16*δ^2*(t-s)*P+4*M^2*δ+z+4*P*(D.read (X s))^2 := by
    by_cases hi : s+δ ≤ r
    · obtain ⟨u,hu,ht⟩ := h.pick hd hr hi
      have hj : u ∈ Icc s t := ⟨by linarith only [hi,hu.1],hu.2.trans hr.2⟩
      have ho := Icc_subset_Icc hj.1 hr.2
      have hy := h.var.growth ho hu.2 (fun _ h' => h.limit _ (ho h'))
      have hq : (D.read (X u))^2 ≤ 8*δ^2*(t-s)+2*(D.read (X s))^2 := by
        linarith only [h.drift hj,sq_nonneg (D.read (X u)-2*D.read (X s))]
      have hi' : ‖X u‖^2 ≤ 2*(‖D.transverse (X u)‖^2+(D.read (X u))^2*P) := split D _
      linarith only [hy,hi',ht,hz,pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (X u)) 2,
        mul_le_mul_of_nonneg_right hq hp,
        mul_le_mul_of_nonneg_left hu.1 (sq_nonneg M)]
    have ho : Icc s r ⊆ Icc s t := Icc_subset_Icc_right hr.2
    have hy := h.var.growth ho hr.1 (fun _ h' => h.limit _ (ho h'))
    linarith only [hy,hh.resolve_left hi,mul_le_mul_of_nonneg_left (not_le.mp hi).le (sq_nonneg M),
      hd,show 0 ≤ δ^2*(t-s)*P by positivity,mul_nonneg hp (sq_nonneg (D.read (X s)))]
  unfold P at he
  unfold cost bias
  have hu : ‖X r‖^2 ≤ j.B (X r)+j.C*‖(X r).1‖^2 := j.initial _
  linarith only [mul_le_mul_of_nonneg_left he hc.le,hu,(abs_le.mp (h.bound hr)).2]

end Window
end Current

end Datum
end HeatSelection.Switch
