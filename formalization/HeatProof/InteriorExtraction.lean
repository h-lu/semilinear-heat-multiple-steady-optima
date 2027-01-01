module

public import HeatProof.CountableExtraction

/-!
# Interior compactness with slack before the state and after the adjoint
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
variable {V : Mat g} {S : Set ℝ} {X f : ℝ → E g} {s t a b r T R M : ℝ}


theorem heat_extract {x : ℕ → H g} {y w : ℕ → Path g}
    (hg : Allowed g) (ha : 0 < a) (ht : a ≤ T)
    (hy : ∀ n, LinearHeat T (x n) (w n) (y n))
    (hx : ∀ n, ‖x n‖ ≤ R) (hw : ∀ n, ∀ r ∈ Icc 0 T, ‖w n r‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ z,
      TendstoUniformlyOn (y ∘ σ) z atTop (Icc a T) := by
  have hh n := uniform_sq_bound (hy n).forcing (ha.le.trans ht)
    ((dt_ae_closed _ _).mono (hw n))
  obtain ⟨u,σ,hσ,hu⟩ := LinearHeat.compact_at hg hy hx hh ha ht
  have hp n := (hy (σ n)).part ha.le ht le_rfl
  have hf n := uniform_sq_bound (hp n).forcing (sub_nonneg.mpr ht)
    ((dt_ae_closed _ _).mono (fun r hr => hw (σ n) (a+r)
      (Icc_subset_Icc ha.le le_rfl (offset_range ht r hr))))
  obtain ⟨z,τ,hτ,_,hl⟩ := LinearHeat.compact_subseq hg
    (Y := fun n => offset a (y (σ n))) (W := fun n => offset a (w (σ n))) hp hu hf
  refine ⟨σ ∘ τ,hσ.comp hτ,fun r => z (r-a),Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl ε hε] with n hn r hr
  simpa [offset] using hn (r-a) ⟨sub_nonneg.mpr hr.1,sub_le_sub_right hr.2 _⟩

variable {U W : ℕ → ℝ → E g}

theorem Arc.extract (hg : Allowed g) (ha : a < s) (ht : t < b) (hst : s ≤ t)
    (h : ∀ n, Arc 0 (Icc a b) (U n) (W n))
    (hu : ∀ n, ∀ r ∈ Icc a b, ‖U n r‖ ≤ R)
    (hw : ∀ n, ∀ r ∈ Icc a b, ‖W n r‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Z,
      TendstoUniformlyOn (U ∘ σ) Z atTop (Icc s t) := by
  have hab := ha.le.trans (hst.trans ht.le)
  obtain ⟨σ,hσ,y,hy⟩ := heat_extract hg (sub_pos.mpr ha)
    (sub_le_sub_right (hst.trans ht.le) _)
    (fun n => (h n).forward hg Subset.rfl hab)
    (fun n => (norm_fst_le _).trans (hu n _ (left_mem_Icc.mpr hab)))
    (M := M) (by
      intro n r hr
      simpa only [total,zero_apply,zero_add,firstPart,offset] using
        (norm_fst_le _).trans (hw n _ (offset_range hab r hr)))
  obtain ⟨τ,hτ,p,hp⟩ := heat_extract hg (sub_pos.mpr ht)
    (sub_le_sub_left (ha.le.trans hst) b)
    (fun n => (h (σ n)).backward hg Subset.rfl hab)
    (fun n => (norm_snd_le _).trans (hu (σ n) _ (right_mem_Icc.mpr hab)))
    (M := M) (by
      intro n r hr
      simp only [Pi.neg_apply,norm_neg,total,zero_apply,zero_add,
        backwards,lastPart]
      exact (norm_snd_le _).trans (hw _ _ ⟨by linarith only [hr.2],sub_le_self _ hr.1⟩))
  refine ⟨σ ∘ τ,hσ.comp hτ,fun r => (y (r-a),p (b-r)),Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hτ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hy ε hε),
    Metric.tendstoUniformlyOn_iff.mp hp ε hε] with n hn hk r hr
  rw [Prod.dist_eq]
  apply max_lt
  · simpa [offset,firstPart] using hn (r-a) ⟨sub_le_sub_right hr.1 _,
      sub_le_sub_right (hr.2.trans ht.le) _⟩
  simpa [backwards,lastPart] using hk (b-r) ⟨sub_le_sub_left hr.2 _,
    sub_le_sub_left (ha.le.trans hr.1) _⟩

end Spectral
end HeatSelection.Switch
