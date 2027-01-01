module

public import HeatProof.PositiveFields

/-!
# Simplicity of the null direction of the limiting form
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Picone
variable {f x y A P : H g} {t : ℝ} {hg : Allowed g} {ht : 0 < t}


variable {W : Op g} {c : ℝ}


structure Ground (A : H g) (W : Op g) (c : ℝ) : Prop where
  pos : 0 < c
  floor : Floor A c
  ne : A ≠ 0
  graph : Dirichlet A (A-W A)
  mult : ∃ b, ActsAs W b ∧ ∀ᵐ ξ ∂dx g, 0 ≤ b ξ

namespace Ground
variable (h : Ground A W c)
include h

theorem diagonal : Diagonal W := ⟨_,h.mult.choose_spec.1⟩

theorem abs_map (x : H g) : magnitude (W x) = W (magnitude x) := by
  obtain ⟨_,hb,hp⟩ := h.mult
  apply Lp.ext
  filter_upwards [hb x,hb (magnitude x),hp,magnitude_ae x,magnitude_ae (W x)]
    with ξ he hf ha hi hj
  rw [hj,hf,he,abs_mul,abs_of_nonneg ha,hi]

theorem quadratic (x : H g) : 0 ≤ ⟪x,W x⟫_ℝ := by
  obtain ⟨_,hb,hp⟩ := h.mult
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hb x,hp] with ξ he ha
  rw [Real.inner_apply,he,mul_left_comm,← sq]
  exact mul_nonneg ha (sq_nonneg _)

theorem fixed (hg : Allowed g) : greenMap hg (W A) = A :=
  (green_iff hg).mpr h.graph

theorem sign (hg : Allowed g) (he : greenMap hg (W x) = x) :
    Positive (W x) ∨ Positive (-(W x)) := by
  by_contra! hn
  have hp : Positive (W A) := by
    obtain ⟨_,hb,hp⟩ := h.mult
    filter_upwards [hb A,hp,h.floor.strict hg h.pos] with ξ hh ha hd
    rw [hh]
    exact mul_nonneg ha hd.le
  have hh := strict_inner hp (fun hz => h.ne (by rw [← h.fixed hg,hz,map_zero]))
    (green_strict_mag hg hn.1 hn.2)
  rw [he,h.abs_map,inner_sub_right,← green_self,h.fixed hg,h.diagonal.symm] at hh
  exact lt_irrefl _ (by simpa only [sub_self] using hh)

theorem simple (hg : Allowed g) (he : greenMap hg (W x) = x)
    (ho : ⟪x,A⟫_ℝ = 0) : x = 0 := by
  have aux (y : H g) (hy : greenMap hg (W y) = y)
      (hp : Positive (W y)) (ho : ⟪y,A⟫_ℝ = 0) : y = 0 := by
    by_cases hz : W y = 0
    · rw [← hy,hz,map_zero]
    have hs := green_ae hg hp hz
    rw [hy] at hs
    exact ((strict_inner ((h.floor.strict hg h.pos).mono fun _ h => h.le)
      h.ne hs).ne (by rw [real_inner_comm,ho])).elim
  rcases h.sign hg he with hp | hp
  · exact aux x he hp ho
  exact neg_eq_zero.mp (aux (-x) (by rw [map_neg,map_neg,he]) (by rwa [map_neg])
    (by rw [inner_neg_left,ho,neg_zero]))

end Ground
end Picone
end HeatSelection.Switch
