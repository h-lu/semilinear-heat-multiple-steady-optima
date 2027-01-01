module

public import HeatProof.FutureComparison

/-!
# The departure from the zero state cannot take place on a fast mode
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}

variable {S I : Set ℝ} {Y R f j u v : Path g} {p : Mode g}


theorem read_order (D : Datum g) (h : Z.1 ≤ F.1) : D.read Z ≤ D.read F := by
  rw [read_formula,read_formula]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hh := positive_inner ((Lp.coeFn_nonneg _).mpr (sub_nonneg.mpr h))
    ((Lp.coeFn_nonneg _).mpr D.state_pos)
  rwa [inner_sub_left,sub_nonneg] at hh

theorem pulse_read {m : D.SlowTest k} (hd : 0 < d) :
    ∃ l : ℝ, 0 < l ∧ ∀ (r : ℝ) (Z : E g), run k d 0 m.x r ≤ Z.1 →
      l*Real.exp (k*r) ≤ D.read Z := by
  obtain ⟨u,hu,hh⟩ := m.x_floor.covers D.state_wall
  refine ⟨_,mul_pos hd hu,fun r Z hz => ?_⟩
  have he : (pulse k d 0 r • u • D.axisPair).1 ≤ Z.1 :=
    (ordered_smul (pulse_pos k 0 r hd).le hh).trans hz
  apply le_trans _ (D.read_order he)
  rw [map_smul,map_smul,read_axis,smul_eq_mul,smul_eq_mul,mul_one,pulse,sub_zero]
  exact le_of_eq (by ring)

theorem slower {α : Type} {l : Filter α} {u v : α → ℝ}
    (h : Tendsto (fun i => u i-v i) l atBot) (C : ℝ) (ha : 0 < a) :
    ∀ᶠ i in l, C*Real.exp (u i) < a*Real.exp (v i) := by
  have ht := (Real.tendsto_exp_atBot.comp h).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const ha] with i hi
  rw [Function.comp_apply,Real.exp_sub,← mul_div_assoc] at hi
  exact (div_lt_iff₀ (Real.exp_pos _)).mp hi

theorem Well.Arrival.slow {X : ℝ → E g} (h : Well.Arrival p D X) (ha : 0 < a) (C : ℝ) :
    ∀ᶠ r in atBot, C*Real.exp (a*r) < D.read (X r) := by
  have hh : ∀ᶠ k : ℝ in 𝓝[>] 0, k < a ∧ (k ≠ 0 → Nonempty (D.SlowTest k)) :=
    ((eventually_lt_nhds ha).and D.has_slow_test).filter_mono nhdsWithin_le_nhds
  obtain ⟨k,hk,hl,hM⟩ := (eventually_mem_nhdsWithin.and hh).exists
  have hk : 0 < k := hk
  obtain ⟨m⟩ := hM hk.ne'
  have hp : AboveWall ((X 0).2) := by
    have he := h.nonneg.2 0
    simp only [Mode.signal,mul_zero,Real.exp_zero,one_smul] at he
    obtain ⟨c,hc,hh⟩ := (mode_floor p).smul (p.height_pos D)
    exact ⟨_,hc,hh.mp ((Lp.coeFn_le _ _).mpr he |>.mono fun _ hu hv => hv.trans hu)⟩
  have hb := h.1.mono (subset_univ (Iic 0))
  obtain ⟨d,hd,hs⟩ := m.past hk (fun r _ => h.nonneg.1 r) hp
    (reference_state hb) (reference_adjoint hb)
  obtain ⟨q,hq,hq'⟩ := pulse_read (m := m) hd
  have ht : Tendsto (fun r : ℝ => a*r-k*r) atBot atBot := by
    simpa only [sub_mul,id] using
      (tendsto_id.const_mul_atBot (sub_pos.mpr hl))
  filter_upwards [slower ht C hq,eventually_le_atBot 0] with r hr ht
  exact hr.trans_le (hq' _ _ (hs _ ht).1)

end Datum
end HeatSelection.Switch
