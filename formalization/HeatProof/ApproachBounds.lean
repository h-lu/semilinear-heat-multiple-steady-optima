module

public import HeatProof.ApproachPrice

/-!
# Uniform state and cost bounds along a sequence realizing a directed price
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}

variable {V : ℕ → Input g} {Y : ℕ → Path g} {X : ℕ → H g} {Durs r : ℕ → ℝ}


theorem ValueLimit.towards (hl : ValueLimit P W) (hp : Model P)
    (hy : ∀ n, Heat P (Durs n) x (V n) (Y n))
    (ht : Tendsto (fun n => Y n (Durs n)) atTop (𝓝 c))
    (hr : Tendsto r atTop (𝓝 0)) (he : ∀ n, defect P W (V n) (Y n) 0 (Durs n) ≤ r n) :
    ∃ S : ℝ, (∀ n, StateBound (Y n) (Durs n) S) ∧
      ∀ T : ℝ, ∃ C : ℝ, ∀ n, T ∈ Icc 0 (Durs n) → cost P T (V n) (Y n) ≤ C := by
  have hh := hl.excess_limit hp (X := fun _ => x) hy tendsto_const_nhds ht hr he
  obtain ⟨E,hE⟩ := hh.bddAbove_range
  obtain ⟨A,_,ha⟩ := hp.error_bound ‖x‖ E
  have hi (n : ℕ) := ha le_rfl (hy n) (hE (mem_range_self n))
  obtain ⟨S,_,_,hs⟩ := hp.bounded_states ‖x‖ A
  refine ⟨S,fun n => hs le_rfl (hy n) (hi n),fun T => ?_⟩
  obtain ⟨C,_,hc⟩ := hp.window_bound ‖x‖ A T
  exact ⟨C,fun n hn => hc le_rfl (hy n) (hi n) le_rfl hn.1 hn.2 (sub_zero _).le⟩

theorem ValueLimit.towards_prefix (hl : ValueLimit P W) (hp : Model P)
    (hy : ∀ n, Heat P (Durs n) x (V n) (Y n)) (hT : Tendsto Durs atTop atTop)
    (hr : Tendsto r atTop (𝓝 0)) (he : ∀ n, defect P W (V n) (Y n) 0 (Durs n) ≤ r n)
    (ht : 0 ≤ T) (hc : ∀ n, T ∈ Icc 0 (Durs n) → cost P T (V n) (Y n) ≤ C) :
    ∃ u y, Calibrated P W T x u y ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => Y (σ n) T) atTop (𝓝 (y T)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hT.eventually (eventually_ge_atTop T))
  let k (n : ℕ) := n+N
  have hk : StrictMono k := fun _ _ h => Nat.add_lt_add_right h _
  have hj n := hN (k n) (Nat.le_add_left _ _)
  obtain ⟨u,y,h,σ,hσ,hu⟩ := hl.calibrated_subseq (V := V ∘ k) (Y := Y ∘ k)
    (X := fun _ => x) hp (fun n => (hy _).restrict hp.geometry ht (hj n))
    tendsto_const_nhds (fun n => hc _ ⟨ht,hj n⟩) (hr.comp hk.tendsto_atTop)
    (fun n => ((hy _).defect_le hp hl le_rfl ht (hj n) le_rfl).trans (he _))
  exact ⟨u,y,h,k ∘ σ,hk.comp hσ,hu.tendsto_at (right_mem_Icc.mpr ht)⟩

end HeatSelection
