module

public import HeatProof.LocalAdjoint

/-!
# Closure of the local adjoint equation away from the right endpoint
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

variable {Y Z : ℕ → Path g}

theorem adjoint_subseq (hp : Model P)
    (h : ∀ n, LocalAdjoint P T (Y n) (Z n))
    (hy : ∀ n, ∀ r ∈ Icc 0 T, BoundedBy (Y n r) S)
    (hz : ∀ n, ∀ r ∈ Icc 0 T, BoundedBy (Z n r) A)
    (hl : ∀ r ∈ Icc 0 T, Tendsto (fun n => Y n r) atTop (𝓝 (y r)))
    (hs : 0 < s) (hs' : s < T) :
    ∃ p : Path g, LocalAdjoint P s y p ∧ (∀ r ∈ Icc 0 s, BoundedBy (p r) A) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ TendstoUniformlyOn (Z ∘ σ) p atTop (Icc 0 s) := by
  obtain ⟨t,hst,ht⟩ := exists_between hs'
  have h₀ := (hs.trans hst).le
  have hT := h₀.trans ht.le
  obtain ⟨K,Q,hQ⟩ := hp.coefficient S
  obtain ⟨C,_,hc⟩ := hp.source_bound S
  let W n := adjointForce hp Q (Y n) (Z n)
  let M := C*‖ones g‖+K*(A*‖ones g‖)
  have hm (n : ℕ) : ∀ᵐ r ∂dt 0 T, ‖W n r‖ ≤ M := by
    filter_upwards [dt_ae_closed 0 T] with r hr
    exact (norm_sub_le _ _).trans (add_le_add (hc _ (hy n r hr)).norm_le
      ((Q.act_le _ _).trans (mul_le_mul_of_nonneg_left (hz n r hr).norm_le Q.nonneg)))
  obtain ⟨x,σ,hσ,hx⟩ := reverse_compact_at (Y := Z) (W := W) hp.geometry
    (fun n => (h n).linear hp hQ (hy n) hT)
    (fun n => (hz n T (right_mem_Icc.mpr hT)).norm_le) hm h₀ ht
  have ht' := Icc_subset_Icc (le_refl 0) ht.le
  obtain ⟨p,f,τ,hτ,hf,hu,he⟩ := reverse_compact (Y := Z ∘ σ) (W := W ∘ σ)
    hp.geometry (fun n => ((h (σ n)).restrict ht.le (fun _ _ => rfl)).linear hp hQ
      (fun r hr => hy _ r (ht' hr)) h₀) hx (fun n => ae_mono (dt_mono le_rfl ht.le) (hm _))
  have hy' (r) (hr : r ∈ Icc 0 t) : BoundedBy (y r) S :=
    BoundedBy.of_tendsto (hl r (ht' hr)) (fun n => hy n r (ht' hr))
  refine ⟨p,localAdjoint_of_linear hp hQ hy' hf (he _ ?_) hs hst,?_,
    σ ∘ τ,hσ.comp hτ,hu.mono (Icc_subset_Icc le_rfl hst.le)⟩
  · filter_upwards [dt_ae_closed 0 t] with r hr
    have hl' := (hl r (ht' hr)).comp (hσ.comp hτ).tendsto_atTop
    exact ((sourceField_cont hp).continuousAt.tendsto.comp hl').sub
      (Q.continuous.continuousAt.tendsto.comp (hl'.prodMk_nhds (hu.tendsto_at hr)))
  intro r hr
  exact BoundedBy.of_tendsto (hu.tendsto_at (Icc_subset_Icc le_rfl hst.le hr))
    (fun n => hz _ r (Icc_subset_Icc le_rfl hs'.le hr))

end HeatSelection
