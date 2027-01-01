module

public import HeatProof.SelectedUnique

/-!
# Tracking on a subinterval using the same adjoint and control representative
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T r μ η C δ R S K B L : ℝ}
    {y z p v q h l : Path g} {u : Input g} {w : Representative g} {c : U g}
    {D : Linearized P a b} {hp : Model P}

theorem Represents.part_residence (hw : Represents T u p w) (hg : Allowed g)
    (ht : Triple P a c b) (hK : 0 ≤ K) (hs : 0 ≤ s) (hr : r ≤ T)
    (hb : ∀ t ∈ Icc s r, BoundedBy (y t-a) (layers K μ s r t) ∧
        BoundedBy (p t-b) (layers K μ s r t)) :
    Residence P a (3*K) μ s r y w p := by
  refine ⟨c,b,ht,fun t h => ?_⟩
  obtain ⟨hy,hp⟩ := hb t h
  have hu : eLpNorm (fun ξ => w t ξ - c ξ) ∞ (du g) ≤ ENNReal.ofReal (layers K μ s r t) := by
    rw [eLpNorm_exponent_top (f := fun ξ => w t ξ - c ξ)
      ((Lp.aestronglyMeasurable (w t)).sub (Lp.aestronglyMeasurable c))]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hw.2.2 t (Icc_subset_Icc hs hr h),ht.2.2,ae_mono (du_le_dx hg) hp,
      ae_mono (du_le_dx hg) (Lp.coeFn_sub (p t) b)] with ξ h₁ h₂ h₃ h₄
    rw [h₄,Pi.sub_apply] at h₃
    rw [h₁,h₂,neg_sub_neg,Real.norm_eq_abs,abs_sub_comm]
    exact h₃
  have hl := layers_nonneg hK μ s r t
  refine (add_le_add (add_le_add hy.eLp hu) hp.eLp).trans_eq ?_
  rw [← ENNReal.ofReal_add hl hl,← ENNReal.ofReal_add (add_nonneg hl hl) hl]
  congr 1
  unfold layers
  ring

theorem Residence.mono {A ν : ℝ} (hh : Residence P a K μ s r y w p)
    (hK : 0 ≤ K) (ha : K ≤ A) (hν : ν ≤ μ) : Residence P a A ν s r y w p := by
  obtain ⟨c,b,ht,hh⟩ := hh
  exact ⟨c,b,ht,fun t h' =>
    (hh t h').trans (ENNReal.ofReal_le_ofReal (layers_mono hK ha hν h'))⟩

theorem shell_inset (μ s r L t : ℝ) :
    shell μ (s+L) (r-L) t = Real.exp (μ*L)*shell μ s r t := by
  rw [shell,shell,mul_add,← Real.exp_add,← Real.exp_add]
  congr 2 <;> ring

end HeatSelection
