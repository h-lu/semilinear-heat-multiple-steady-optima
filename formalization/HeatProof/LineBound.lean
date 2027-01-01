module

public import HeatProof.PencilCompact

/-!
# Uniform bound for the coupled equations on a regular line
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}
variable {ν σ : ℝ} {i k z w : H g}
variable {D : Linearized P a p} {hg : Allowed g} {hp : Model P}

open Interpolation

theorem RegularLine.bound (h : RegularLine hg D σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃ν : ℝ⦄ ⦃F X : Modes g⦄, Pencil hg D σ ν F X → ‖X‖ ≤ C*‖F‖ := by
  by_contra! hn
  have he (n : ℕ) : ∃ (ν : ℝ) (F X : Modes g), Pencil hg D σ ν F X ∧
      ‖X‖ = 1 ∧ ‖F‖ ≤ mesh n := by
    obtain ⟨ν,F,X,h₀,h₁⟩ := hn _ (inv_pos.mpr (mesh_pos n))
    have hx := lt_of_le_of_lt (mul_nonneg (inv_pos.mpr (mesh_pos n)).le (norm_nonneg _)) h₁
    refine ⟨_,_,_,h₀.smul ‖X‖⁻¹,?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hx).le,inv_mul_cancel₀ hx.ne']
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hx).le,inv_mul_le_iff₀ hx,mul_comm]
    exact ((inv_mul_lt_iff₀ (mesh_pos n)).mp h₁).le
  choose N F X hp hx hf using he
  obtain ⟨K,hK,hb⟩ := pencil_compact hg D σ
  obtain ⟨⟨ν,x⟩,_,ι,hι,hl⟩ := hK.tendsto_subseq
    (x := fun n => (N n,X n)) (fun n => hb _ _ _ (hp n) (hx n) ((hf n).trans (mesh_le n)))
  have hX : Tendsto (X ∘ ι) atTop (𝓝 x) := hl.snd_nhds
  have hF : Tendsto F atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _) hf mesh_tendsto)
  have hz := h (pencil_limit (fun n => hp (ι n)) (ν := ν) hl.fst_nhds
    (hF.comp hι.tendsto_atTop) hX)
  have he' : ‖x‖ = 1 :=
    tendsto_nhds_unique hX.norm (by simpa only [Function.comp_apply,hx] using!
      (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))))
  simp [hz] at he'

def modeSq (X : Modes g) := ‖X.1.1‖^2 + ‖X.1.2‖^2 + (‖X.2.1‖^2 + ‖X.2.2‖^2)

theorem modeSq_bounds (X : Modes g) : ‖X‖^2 ≤ modeSq X ∧ modeSq X ≤ 4*‖X‖^2 := by
  have h {b c : H g} :
      ‖(b,c)‖^2 ≤ ‖b‖^2 + ‖c‖^2 ∧ ‖b‖^2 + ‖c‖^2 ≤ 2*‖(b,c)‖^2 := by
    rw [Prod.norm_def]
    rcases le_total ‖b‖ ‖c‖ with h'|h'
    · rw [max_eq_right h']
      constructor <;> linarith only [sq_nonneg ‖b‖,pow_le_pow_left₀ (norm_nonneg _) h' 2]
    rw [max_eq_left h']
    constructor <;> linarith only [sq_nonneg ‖c‖,pow_le_pow_left₀ (norm_nonneg _) h' 2]
  obtain ⟨⟨b,c⟩,⟨d,e⟩⟩ := X
  obtain ⟨h₁,h₂⟩ := h (b := b) (c := c)
  obtain ⟨h₃,h₄⟩ := h (b := d) (c := e)
  simp only [modeSq,Prod.norm_def]
  simp only [Prod.norm_def] at h₁ h₂ h₃ h₄
  rcases le_total (max ‖b‖ ‖c‖) (max ‖d‖ ‖e‖) with h'|h'
  · rw [max_eq_right h']
    constructor <;> linarith only [h₁,h₂,h₃,h₄,sq_nonneg (max ‖b‖ ‖c‖),
      pow_le_pow_left₀ ((norm_nonneg _).trans (le_max_left _ _)) h' 2]
  rw [max_eq_left h']
  constructor <;> linarith only [h₁,h₂,h₃,h₄,sq_nonneg (max ‖d‖ ‖e‖),
    pow_le_pow_left₀ ((norm_nonneg _).trans (le_max_left _ _)) h' 2]

theorem RegularLine.square (h : RegularLine hg D σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃ν : ℝ⦄ ⦃F X : Modes g⦄,
      Pencil hg D σ ν F X → modeSq X ≤ C * modeSq F := by
  obtain ⟨L,hL,hl⟩ := h.bound
  refine ⟨4*L^2,by positivity,fun _ F X hp => (modeSq_bounds X).2.trans ?_⟩
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hl hp) 2
  rw [mul_pow] at hh
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (modeSq_bounds F).1 (sq_nonneg _))) (by norm_num)

end HeatSelection
