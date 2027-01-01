module

public import HeatProof.MotionClosure

/-!
# Compactness on a shorter interval using the state return at a positive time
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

theorem motion_compact
    (hm : ∀ n, ApproxMotion hg D U (d n) (X n) (Y n) (V n) (Q n) (H₀ n) (L₀ n))
    (ha : 0 ≤ α) (hτ : 0 < τ) (ht : τ ≤ T) (hu : T < U)
    (hd : ∀ n, d n ≤ 1) (hl : Tendsto d atTop (𝓝 0))
    (hb : ∀ n, ∀ r ∈ Icc 0 U, expPair α r (X n r) (Y n r) ≤ 1)
    (he : ∀ n, dist (X n τ) (X n 0) ≤ d n) :
    ∃ (x p : Path g) (σ : ℕ → ℕ), StrictMono σ ∧ InteriorMotion hg D T x p ∧
      TendstoUniformlyOn (X ∘ σ) x atTop (Icc 0 T) ∧
      TendstoUniformlyOn (Y ∘ σ) p atTop (Icc 0 T) := by
  have ht' := hτ.le.trans ht
  have hm' n := (hm n).restrict ht' hu.le
  have hb' n r (hr : r ∈ Icc 0 T) := hb n r (Icc_subset_Icc_right hu.le hr)
  obtain ⟨a₀,i,hi,ha₀⟩ := initial_extract hm' ha hτ ht hd hl hb' he
  obtain ⟨x,j,hj,hx,hX⟩ := LinearHeat.compact_subseq
    (Y := X ∘ i) (W := fun n => V (i n)-H₀ (i n)) hg
    (fun n => (hm' (i n)).state.linear ht') ha₀
    (fun n => (hm' (i n)).forward_bound ht' ha (hd _) (hb' _))
  let k := i ∘ j
  have hk : StrictMono k := hi.comp hj
  obtain ⟨b₀,m,hm₀,hb₀⟩ := terminal_extract (X := X ∘ k) (Y := Y ∘ k)
    (d := d ∘ k) (fun n => hm (k n)) ha ht' hu (fun _ => hd _) (fun _ => hb _)
  let s := k ∘ m
  obtain ⟨p,j',hj',hp,hY⟩ := LinearHeat.compact_subseq
    (Y := fun n => backwards T (Y (s n))) (W := fun n => backwards T (-Q (s n)-L₀ (s n))) hg
    (fun n => (hm' (s n)).reverse ht') hb₀
    (fun n => (hm' (s n)).backward_bound ht' ha (hd _) (hb' _))
  let σ := s ∘ j'
  have hσ : StrictMono σ := (hk.comp hm₀).comp hj'
  have h₁ : TendstoUniformlyOn (X ∘ σ) x atTop (Icc 0 T) :=
    uniform_subseq hX (hm₀.comp hj')
  have h₂ := uniform_reverse hY
  simp only [Function.comp_apply,backwards_invol] at h₂
  refine ⟨x,backwards T p,σ,hσ,?_,h₁,h₂⟩
  exact motion_closure (X := X ∘ σ) (Y := Y ∘ σ) (d := d ∘ σ)
    (fun n => hm' (σ n)) ht' (hl.comp hσ.tendsto_atTop) hx (backwards_cont hp) h₁ h₂

end HeatSelection
