module

public import HeatProof.BarrierStart

/-!
# The only critical states of the tuned problem
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Bounds.Valid
variable {D : Datum g} {b : Bounds D} {w : D.Well} {m : Margin b} (h : Valid m w)

variable {x : H g} {y : Path g} {u : Input g} {T : ℝ}


theorem lower_start (hy : Heat (D.task w.ε w.β) T x u y)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T)
    (ho : ∀ r ∈ Icc 0 t, w.barrier x/2 ≤ w.barrier (y r)) :
    m.coef*(t*(w.barrier x/2)) ≤
      2*excess (D.task w.ε w.β) T u y + h.endpoint (y T) - h.endpoint x := by
  apply le_trans _ (h.piece hy le_rfl ht')
  apply mul_le_mul_of_nonneg_left _ m.coef_pos.le
  have hi : Integrable (fun r => w.barrier (y r)) (dt 0 T) := (w.barrier_cont.comp_continuousOn hy.2.2.1).integrableOn_Icc
  have hh := integral_mono_ae (integrable_const (w.barrier x/2))
    (hi.mono_measure (dt_mono le_rfl ht')) ((dt_ae_closed 0 t).mono ho)
  rwa [integral_const,dt_univ ht,sub_zero,smul_eq_mul] at hh

include h in
theorem critical_null (hx : x ∈ critical (D.task w.ε w.β)) : w.barrier x ≤ 0 := by
  by_contra! hn
  obtain ⟨L,V,Y,hl,hy,hc,hr⟩ := w.model.critical_return hx
  obtain ⟨E,_,he⟩ := w.model.error_bound ‖x‖ 1
  obtain ⟨C,_,hw⟩ := w.model.window_bound ‖x‖ E 1
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hl.eventually (eventually_ge_atTop 1)).and (hc.eventually_le_const one_pos))
  let τ : ℕ → ℕ := fun n => N+n
  have hτ : StrictMono τ := fun _ _ ha => Nat.add_lt_add_left ha _
  have ht (n : ℕ) : 1 ≤ L (τ n) := (hN _ (Nat.le_add_right N n)).1
  have hu (n : ℕ) : Heat (D.task w.ε w.β) 1 x (V (τ n)) (Y (τ n)) :=
    (hy _).restrict D.hg zero_le_one (ht n)
  have hcost (n : ℕ) : cost (D.task w.ε w.β) 1 (V (τ n)) (Y (τ n)) ≤ C :=
    hw le_rfl (hy _) (he le_rfl (hy _) (hN _ (Nat.le_add_right N n)).2)
      le_rfl zero_le_one (ht n) (by norm_num)
  obtain ⟨_,z,hz,_,σ,hσ,hs⟩ := Heat.lsc_subseq w.model hu tendsto_const_nhds hcost
  obtain ⟨t,ht₀,ht₁,hh⟩ := w.initial hz.2.2.1 hz.2.2.2.1 hs hn
  have hd := (((hc.const_mul 2).add (h.endpoint_cont.continuousAt.tendsto.comp hr)).sub_const
    (h.endpoint x)).comp (hτ.comp hσ).tendsto_atTop
  rw [mul_zero,zero_add,sub_self] at hd
  apply (mul_pos m.coef_pos (mul_pos ht₀ (half_pos hn))).not_ge
  exact ge_of_tendsto hd (hh.mono fun n he => h.lower_start (hy _) ht₀.le
    (ht₁.trans (ht (σ n))) he)

include h in
theorem critical_eq : critical (D.task w.ε w.β) = {w.a,0} := by
  refine Subset.antisymm (fun x hx => w.barrier_null (h.critical_null hx)) ?_
  rw [← h.wells_eq]
  exact w.model.wells_subset_critical h.mean

end Datum.Bounds.Valid
end HeatSelection.Switch
