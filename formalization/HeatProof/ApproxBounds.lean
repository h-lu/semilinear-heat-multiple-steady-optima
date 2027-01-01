module

public import HeatProof.ApproxMotion

/-!
# Control of both distributed heat sources at a normalized maximum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ α : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L ε δ : ℝ}

variable {X Y V Q H₀ L₀ : ℕ → Path g} {d : ℕ → ℝ} {τ U A : ℝ}

theorem ApproxMotion.forward_bound (hm : ApproxMotion hg D T δ x p v q h l)
    (ht : 0 ≤ T) (ha : 0 ≤ α) (hd : δ ≤ 1)
    (hb : ∀ r ∈ Icc 0 T, expPair α r (x r) (p r) ≤ 1) :
    (∫ r, ‖(v-h) r‖^2 ∂dt 0 T) ≤ 2*(1+T*(‖D.Q‖+1)^2) := by
  refine force_sq_of_error ht (hm.state.linear ht).forcing
    (linF_cont hg D (hm.state.primitive.continuous ht)
      (hm.costate.primitive.continuous ht)) ?_ (hm.errors ht).1 hd
  intro r hr
  obtain ⟨hx,hp⟩ := expPair_bounds ha hr.1 (hb r hr)
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact add_le_add ((D.Q.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx))
    ((feedbackMap_bound hg _).trans hp)

theorem ApproxMotion.backward_bound (hm : ApproxMotion hg D T δ x p v q h l)
    (ht : 0 ≤ T) (ha : 0 ≤ α) (hd : δ ≤ 1)
    (hb : ∀ r ∈ Icc 0 T, expPair α r (x r) (p r) ≤ 1) :
    (∫ r, ‖backwards T (-q-l) r‖^2 ∂dt 0 T) ≤ 2*(1+T*(‖D.Q‖+‖D.M‖)^2) := by
  rw [reverse_sq]
  refine force_sq_of_error ht (hm.costate.1.neg.sub hm.costate.2.1)
    (linB_cont D (hm.state.primitive.continuous ht)
      (hm.costate.primitive.continuous ht)) ?_ (hm.errors ht).2 hd
  intro r hr
  obtain ⟨hx,hp⟩ := expPair_bounds ha hr.1 (hb r hr)
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  exact add_le_add ((D.Q.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hp))
    ((D.M.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx))

theorem ApproxMotion.reverse (hm : ApproxMotion hg D T δ x p v q h l)
    (ht : 0 ≤ T) : LinearHeat T (p T) (backwards T (-q-l)) (backwards T p) := by
  have he := hm.costate.reverse_full.linear ht
  rw [backwards_start] at he
  exact he

theorem initial_extract
    (hm : ∀ n, ApproxMotion hg D T (d n) (X n) (Y n) (V n) (Q n) (H₀ n) (L₀ n))
    (ha : 0 ≤ α) (hτ : 0 < τ) (ht : τ ≤ T)
    (hd : ∀ n, d n ≤ 1) (hl : Tendsto d atTop (𝓝 0))
    (hb : ∀ n, ∀ r ∈ Icc 0 T, expPair α r (X n r) (Y n r) ≤ 1)
    (he : ∀ n, dist (X n τ) (X n 0) ≤ d n) :
    ∃ z : H g, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => X (σ n) 0) atTop (𝓝 z) := by
  have ht' := hτ.le.trans ht
  obtain ⟨z,σ,hσ,hz⟩ := LinearHeat.compact_at (X := fun n => X n 0)
    (W := fun n => V n - H₀ n) (Y := X) hg (fun n => (hm n).state.linear ht')
    (fun n => (expPair_bounds ha le_rfl (hb n 0 (left_mem_Icc.mpr ht'))).1)
    (fun n => (hm n).forward_bound ht' ha (hd n) (hb n)) hτ ht
  exact ⟨z,σ,hσ,hz.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun n => he (σ n)) (hl.comp hσ.tendsto_atTop))⟩

theorem terminal_extract
    (hm : ∀ n, ApproxMotion hg D U (d n) (X n) (Y n) (V n) (Q n) (H₀ n) (L₀ n))
    (ha : 0 ≤ α) (ht : 0 ≤ T) (hu : T < U) (hd : ∀ n, d n ≤ 1)
    (hb : ∀ n, ∀ r ∈ Icc 0 U, expPair α r (X n r) (Y n r) ≤ 1) :
    ∃ z : H g, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => Y (σ n) T) atTop (𝓝 z) := by
  have hu' := ht.trans hu.le
  obtain ⟨z,σ,hσ,hz⟩ := LinearHeat.compact_at (X := fun n => Y n U)
    (W := fun n => backwards U (-Q n-L₀ n)) (Y := fun n => backwards U (Y n))
    hg (fun n => (hm n).reverse hu')
    (fun n => (expPair_bounds ha hu' (hb n U (right_mem_Icc.mpr hu'))).2)
    (fun n => (hm n).backward_bound hu' ha (hd n) (hb n))
    (sub_pos.mpr hu) (sub_le_self _ ht)
  simp only [backwards,sub_sub_cancel] at hz
  exact ⟨_,_,hσ,hz⟩

end HeatSelection
