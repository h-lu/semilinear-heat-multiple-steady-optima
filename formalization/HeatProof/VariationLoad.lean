module

public import HeatProof.ShiftWindow

/-!
# A scale-independent bound on the forcing in a difference of optimal motions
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
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}
    {S I : Set ℝ} {Y R f j u v : Path g} {p : Mode g}


theorem Sector.norm {H : ℝ} (h : Sector H ε Z F) : ‖F‖ ≤ 6*H*‖Z‖ := by
  have hp := zero_le_one.trans h.large
  have hh := (real_inner_le_norm Z.1 F.2).trans (mul_le_mul (norm_fst_le _)
    (norm_snd_le _) (norm_nonneg _) (norm_nonneg _))
  have hj := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*H by positivity)
  have hd := mul_le_of_le_one_right (show 0 ≤ 1+14*H^2 by positivity) h.unit
  have he := one_le_pow₀ h.large (n := 2)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h.pairing,hj,sq_nonneg ‖Z‖,sq_nonneg (‖F‖-2*H*‖Z‖),mul_le_mul_of_nonneg_right hd
    (sq_nonneg ‖Z‖),mul_le_mul_of_nonneg_right he (sq_nonneg ‖Z‖)]

namespace Variation
variable {X W : ℝ → E g} {K M : ℝ} (h : D.Variation K ε S X W)
include h

def coefficient (D : Datum g) (K : ℝ) := ‖D.ref‖+6*Well.span D K

omit h in
theorem coefficient_pos (D : Datum g) (hK : 0 ≤ K) : 0 < coefficient D K := by
  unfold coefficient
  linarith only [Well.span_large D hK,norm_nonneg D.ref]

theorem total_bound (ht : t ∈ S) (hm : ‖X t‖ ≤ M) :
    ‖total D.ref X W t‖ ≤ coefficient D K*M := by
  have hs := h.sector _ ht
  apply (norm_add_le _ _).trans
  apply (add_le_add (D.ref.le_opNorm (X t)) hs.norm).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left hm
    (by linarith only [norm_nonneg D.ref,hs.large])

theorem interior (hK : 0 ≤ K) (hi : Icc (t-1) (t+1) ⊆ S) (hM : 0 ≤ M)
    (hm : ∀ r ∈ Icc (t-1) (t+1), ‖X r‖ ≤ M) :
    PairBound (X t) (smoothSize g M (coefficient D K*M)) :=
  h.arc.spatial D.hg hi (mul_nonneg (coefficient_pos D hK).le hM) hm
    (fun r hr => h.total_bound (hi hr) (hm r hr))

end Variation

end Datum
end HeatSelection.Switch
