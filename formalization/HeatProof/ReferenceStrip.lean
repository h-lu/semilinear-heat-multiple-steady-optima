module

public import HeatProof.CompactOscillation

/-!
# A uniform exclusion estimate on the complement of the slow direction
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral

namespace Datum
variable (D : Datum g) {X Y Z F : E g} {V : Mat g} {r s t : ℝ}


theorem no_null (hh : EigenPair D.ref 0 r X Y)
    (hx : symp D.conjugate X = 0) (hy : symp D.conjugate Y = 0) :
    X = 0 ∧ Y = 0 := by
  have hi : symp D.conjugate D.axisPair ≠ 0 := by
    rw [symp_skew]
    exact neg_ne_zero.mpr (generalized_pos D.conjugate_graph).ne'
  have hs (X : E g) (he : ∃ c : ℝ, X = c • D.axisPair)
      (h : symp D.conjugate X = 0) : X = 0 := by
    obtain ⟨u,rfl⟩ := he
    rw [symp_smul] at h
    rw [(mul_eq_zero.mp h).resolve_right hi,zero_smul]
  exact ⟨hs X (imaginary_kernel hh).1 hx,hs Y (imaginary_kernel hh).2 hy⟩

open Interpolation

theorem strip_gap : ∃ δ : ℝ, 0 < δ ∧
    ∀ ⦃ν : ℝ⦄ ⦃X Y f j : E g⦄, Osc D.ref ν X Y f j → ‖(X,Y)‖ = 1 →
    ‖(f,j)‖ ≤ δ → |symp D.conjugate X| ≤ δ → |symp D.conjugate Y| ≤ δ → False := by
  by_contra! hn
  choose N U W A B h hh hf hu hw using fun n => hn (mesh n) (mesh_pos n)
  obtain ⟨C,hC,hc⟩ := Osc.compact_set D.hg D.ref
  obtain ⟨⟨ν,X,Y⟩,_,σ,hσ,ht⟩ := hC.tendsto_subseq (x := fun n => (N n,U n,W n))
    (fun n => hc (h n) (hh n) ((hf n).trans (mesh_le _)))
  have hz : Tendsto (fun n => (A n,B n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hf mesh_tendsto)
  have hx : Tendsto (U ∘ σ) atTop (𝓝 X) := ht.snd_nhds.fst_nhds
  have hy : Tendsto (W ∘ σ) atTop (𝓝 Y) := ht.snd_nhds.snd_nhds
  have he := Osc.closed D.hg (V := D.ref) (fun n => h (σ n)) ht.fst_nhds hx hy
    (hz.fst_nhds.comp hσ.tendsto_atTop) (hz.snd_nhds.comp hσ.tendsto_atTop)
  have low {Z : ℕ → E g} {z : E g} (hZ : Tendsto (Z ∘ σ) atTop (𝓝 z))
      (hs : ∀ n, |symp D.conjugate (Z n)| ≤ mesh n) : symp D.conjugate z = 0 :=
    tendsto_nhds_unique (((dual D.conjugate).continuous.tendsto _).comp hZ)
      (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => hs (σ n)) (mesh_tendsto.comp hσ.tendsto_atTop)))
  have hn' : ‖(X,Y)‖ = 1 :=
    tendsto_nhds_unique ht.snd_nhds.norm (tendsto_const_nhds.congr fun _ => (hh _).symm)
  obtain ⟨ha,hb⟩ := D.no_null he (low hx hu) (low hy (fun n => (hw n).1))
  simp [ha,hb] at hn'

end Datum
end HeatSelection.Switch
