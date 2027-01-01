module

public import HeatProof.WeightedSpace

/-!
# Full-line solvability with a small Lipschitz right hand side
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

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}

namespace Decay
variable (d : Decay D) {δ M K : ℝ}

variable {L : ℝ} {G : ℝ → E g → E g}


theorem difference (hδ : 0 < δ) (hz : δ ≤ d.k)
    (h : Arc D.ref univ X f) (hx : Growth δ X)
    (j : Arc D.ref univ Y k) (hy : Growth δ Y) (hf : ExpBound δ M (f-k))
    (hp : ‖D.posCoord (X 0-Y 0)‖ ≤ M) (hv : ‖D.velCoord (X 0-Y 0)‖ ≤ M) :
    ExpBound δ (d.coeff δ*M) (X-Y) :=
  d.estimate hδ hz (h.sub j) (hx.sub hy) hf hp hv

theorem weighted_map (hδ : 0 < δ) (hz : δ ≤ d.k)
    (hL : 0 ≤ L) (hs : d.coeff δ*L < 1)
    (hc : ∀ X, Continuous X → Continuous (fun t => G t (X t)))
    (hg : Growth δ (fun t => G t 0))
    (hl : ∀ t x y, ‖G t x-G t y‖ ≤ L*‖x-y‖) (a b : ℝ) :
    ∃ X, Arc D.ref univ X (fun t => G t (X t)) ∧ Growth δ X ∧
      D.posCoord (X 0) = a ∧ D.velCoord (X 0) = b := by
  let A := fun (U : Paths g) t => G t (expand δ U t)
  have ha (U : Paths g) : Growth δ (A U) := by
    obtain ⟨R,hR,hr⟩ := hg
    apply ExpBound.growth (R := L*‖U‖+R)
    intro t
    rw [add_mul,mul_assoc]
    apply (norm_le_norm_sub_add (A U t) (G t 0)).trans
    apply add_le_add _ (hr t)
    exact (hl t _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa only [sub_zero] using expand_bound δ U t) hL)
  have he (U : Paths g) : ∃ W, Arc D.ref univ (expand δ W) (A U) ∧
      D.posCoord (expand δ W 0) = a ∧ D.velCoord (expand δ W 0) = b := by
    obtain ⟨X,hx,ht,hu⟩ := d.solve hδ hz (hc _ (expand_cont δ U)) (ha U) a b
    obtain ⟨W,hw⟩ := ht.represent (continuousOn_univ.mp hx.cont)
    exact ⟨W,by rw [hw];exact ⟨hx,hu⟩⟩
  choose T hT hp hv using he
  have hK := zero_le_one.trans (d.coeff_large hδ)
  have hh : ContractingWith (⟨d.coeff δ*L,mul_nonneg hK hL⟩ : NNReal) T := by
    refine ⟨hs,LipschitzWith.of_dist_le_mul ?_⟩
    intro U W
    have hf : ExpBound δ (L*‖U-W‖) (A U-A W) := by
      intro t
      have ht := expand_bound δ (U-W)
      rw [expand_sub] at ht
      rw [mul_assoc]
      exact (hl t _ _).trans (mul_le_mul_of_nonneg_left (ht t) hL)
    rw [dist_eq_norm,dist_eq_norm]
    change ‖T U-T W‖ ≤ d.coeff δ*L*‖U-W‖
    rw [mul_assoc]
    apply expand_le (δ := δ)
    rw [expand_sub]
    exact d.difference hδ hz (hT U) (expand_bound δ _).growth (hT W)
      (expand_bound δ _).growth hf (by rw [map_sub,hp,hp,sub_self,norm_zero];exact hf.nonneg)
      (by rw [map_sub,hv,hv,sub_self,norm_zero];exact hf.nonneg)
  let U := hh.fixedPoint T
  have hu : T U = U := hh.fixedPoint_isFixedPt
  have hr := hT U
  rw [hu] at hr
  exact ⟨expand δ U,hr,(expand_bound δ U).growth,hu ▸ hp U,hu ▸ hv U⟩

end Decay

end Spectral
end HeatSelection.Switch
