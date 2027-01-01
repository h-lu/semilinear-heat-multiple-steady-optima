module

public import HeatProof.WallDivision

/-!
# Ground state inequality for every real Dirichlet graph element
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Picone
variable {f h x y A P : H g} {t : ℝ} {hg : Allowed g} {ht : 0 < t}


variable {Q M W : Op g} {c k : ℝ}

theorem products (hg : Allowed g) (ha : Positive A) (hp : Positive (Q A))
    (hw : Diagonal W) (hm : Diagonal M) (hq : Diagonal Q)
    (hA : Dirichlet A (A-W A)) (hP : Dirichlet (Q A) (Q A-M A))
    {F : Op g} (hf : Diagonal F) (hd : Dirichlet (F A) y) :
    ⟪F A,M (F A)⟫_ℝ + ⟪Q (F A),W (F A)⟫_ℝ ≤ 2*⟪Q (F A),F A-y⟫_ℝ := by
  have hh := graph hg ha hp hf.choose_spec hA hP
    (k := F A-y) (by rwa [sub_sub_cancel])
  rw [hf.symm (F A),hf.symm (F (Q A)),hf.comm hq,hf.comm hw,hf.comm hm] at hh
  exact hh

theorem comparison (hg : Allowed g) (hc : 0 < c) (ha : Floor A c) (hp : Positive (Q A))
    (hw : Diagonal W) (hm : Diagonal M) (hq : Diagonal Q)
    (hA : Dirichlet A (A-W A)) (hP : Dirichlet (Q A) (Q A-M A)) (hd : Dirichlet x y) :
    ⟪x,M x⟫_ℝ + ⟪Q x,W x⟫_ℝ ≤ 2*⟪Q x,x-y⟫_ℝ := by
  refine Carleman.dirichlet_induction hg
    (Q := fun x y => ⟪x,M x⟫_ℝ + ⟪Q x,W x⟫_ℝ ≤ 2*⟪Q x,x-y⟫_ℝ) ?_ ?_ hd
  · intro φ hφ
    obtain ⟨F,hF,e⟩ := ha.smooth hg hc hφ
    rw [← e]
    exact products hg ((ha.strict hg hc).mono fun _ h => h.le) hp hw hm hq hA hP hF
      (by rw [e]; exact wall_dirichlet hg hφ)
  intro X Y x y h hx hy
  have ht := (Q.continuous.tendsto _).comp hx
  apply le_of_tendsto_of_tendsto' ((hx.inner (𝕜 := ℝ)
    ((M.continuous.tendsto _).comp hx)).add (ht.inner ((W.continuous.tendsto _).comp hx)))
    ((ht.inner (hx.sub hy)).const_mul 2)
  exact h

theorem scalar (hg : Allowed g) (hc : 0 < c) (ha : Floor A c)
    (hw : Diagonal W) (hA : Dirichlet A (A-W A)) (hd : Dirichlet x y) :
    ⟪x,W x⟫_ℝ ≤ ⟪x,x-y⟫_ℝ := by
  have h := comparison hg hc ha ((ha.strict hg hc).mono fun _ h => h.le)
    hw hw (Diagonal.id g) hA hA hd
  simp only [ContinuousLinearMap.id_apply] at h
  linarith only [h]

theorem lower (hg : Allowed g) (hc : 0 < c) (ha : Floor A c)
    (hp : ∀ᵐ ξ ∂dx g, k * A ξ ≤ Q A ξ)
    (hw : Diagonal W) (hm : Diagonal M) (hq : Diagonal Q)
    (hA : Dirichlet A (A-W A)) (hP : Dirichlet (Q A) (Q A-M A)) (hd : Dirichlet x y) :
    2*k*(⟪x,x-y⟫_ℝ - ⟪x,W x⟫_ℝ) ≤
      2*⟪Q x,x-y⟫_ℝ - (⟪x,M x⟫_ℝ + ⟪Q x,W x⟫_ℝ) := by
  let I := ContinuousLinearMap.id ℝ (H g)
  have h₁ : Positive ((Q-k • I) A) := by
    filter_upwards [hp,Lp.coeFn_sub (Q A) (k • A),Lp.coeFn_smul k A] with ξ he hs hh
    change 0 ≤ (Q A-k • A) ξ
    rw [hs,Pi.sub_apply,hh,Pi.smul_apply,smul_eq_mul]
    exact sub_nonneg.mpr he
  have h₂ : Dirichlet ((Q-k • I) A) ((Q-k • I) A - (M-k • W) A) := by
    change Dirichlet (Q A - k • A) (Q A - k • A - (M A - k • W A))
    rw [sub_sub_sub_comm,← smul_sub]
    exact hP.sub (hA.smul k)
  have h := comparison hg hc ha h₁ hw (hm.sub (hw.smul k))
    (hq.sub ((Diagonal.id g).smul k)) hA h₂ hd
  simp only [I,sub_apply,smul_apply,ContinuousLinearMap.id_apply,inner_sub_left,inner_sub_right,
    real_inner_smul_right,real_inner_smul_left] at h
  rw [inner_sub_right,inner_sub_right]
  linarith only [h]

end Picone
end HeatSelection.Switch
