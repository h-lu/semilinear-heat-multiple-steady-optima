module

public import HeatProof.IncrementScalar

/-!
# Pointwise forcing bounds without differentiating a solution map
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
namespace Datum.Well
variable {D : Datum g} {w : D.Well} {K T z M C s t r k e a b c d : ℝ}
    {X Y : ℝ → E g} {S : Set ℝ} {p : Mode g}


open Bounds

theorem drive_increment (w : D.Well) (hm : BoundedBy (deltaPath z X Y t).1 M)
    (he : w.ε*M ≤ e) :
    inside D.hg (deltaPath z X Y t).2 ≤ w.driveDiff z X Y t + e • ones g := by
  let q := z • (Shape (X t).1-Shape (Y t).1)
  have hh : BoundedBy q M := by
    filter_upwards [hm,Lp.coeFn_smul z ((X t).1-(Y t).1),Lp.coeFn_sub (X t).1 (Y t).1,
      Lp.coeFn_smul z (Shape (X t).1-Shape (Y t).1),
      Lp.coeFn_sub (Shape (X t).1) (Shape (Y t).1),Shape_ae (X t).1,Shape_ae (Y t).1]
      with ξ hd h₁ h₂ h₃ h₄ hx hy
    simp only [deltaPath,Prod.smul_fst,h₁,Pi.smul_apply,smul_eq_mul,Prod.fst_sub,
      h₂,Pi.sub_apply,abs_mul] at hd
    rw [show q ξ = _ from h₃,Pi.smul_apply,smul_eq_mul,h₄,Pi.sub_apply,hx,hy,abs_mul]
    exact (mul_le_mul_of_nonneg_left (shape_dist _ _) (abs_nonneg _)).trans hd
  have hq := scale_bounded hh w.ε
  rw [Real.norm_eq_abs,abs_of_pos w.ep] at hq
  apply sub_le_iff_le_add'.mp
  have hu : inside D.hg (deltaPath z X Y t).2-w.driveDiff z X Y t = w.ε • q := by
    simp only [deltaPath,Prod.smul_snd,Prod.snd_sub,map_smul,map_sub,driveDiff,Params.drive,
      q,smul_sub,smul_comm w.ε z]
    change _ - (z • inside D.hg (X t).2-z • w.ε • Shape (X t).1 -
      (z • inside D.hg (Y t).2-z • w.ε • Shape (Y t).1)) = _
    abel
  rw [hu]
  exact unit_upper (hq.mono he)

def gain (w : D.Well) (ξ : Space g) (r : ℝ) := w.l*D.N ξ*bend r

theorem gain_range (w : D.Well) (ξ : Space g) (r : ℝ) :
    w.gain ξ r ∈ Icc 0 (D.threshold*D.N ξ) :=
  ⟨mul_nonneg (mul_nonneg w.l_pos.le (D.pos _)) (Local.bend_pos _).le,
    (mul_le_of_le_one_right (mul_nonneg w.l_pos.le (D.pos _))
      ((le_abs_self _).trans (Local.bend_bound _))).trans (mul_le_mul_of_nonneg_right
        w.l_lt.le (D.pos _))⟩

theorem load_increment (hw : w.Slim) (hc : 0 ≤ C) (hy : BoundedBy (Y t).2 C)
    (hm : PairBound (deltaPath z X Y t) M) :
    ∀ᵐ ξ ∂dx g, ∃ r ∈ uIcc ((X t).1 ξ) ((Y t).1 ξ),
      |w.loadDiff z X Y t ξ-w.gain ξ r*(deltaPath z X Y t).1 ξ| ≤ defectSize w.ε C M := by
  filter_upwards [hy,hm.1,hm.2,Lp.coeFn_smul z ((X t).1-(Y t).1),Lp.coeFn_smul z ((X t).2-(Y t).2),
    Lp.coeFn_sub (X t).1 (Y t).1,Lp.coeFn_sub (X t).2 (Y t).2,
    Lp.coeFn_smul z (w.params.load (X t)-w.params.load (Y t)),
    Lp.coeFn_sub (w.params.load (X t)) (w.params.load (Y t)),
    w.params.load_ae (X t),w.params.load_ae (Y t)] with ξ hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hx hy
  obtain ⟨r,hr,hs⟩ := slope_between ((X t).1 ξ) ((Y t).1 ξ)
  refine ⟨r,hr,?_⟩
  simp only [deltaPath,Prod.smul_fst,Prod.smul_snd,h₃,h₄,Pi.smul_apply,smul_eq_mul,
    Prod.fst_sub,Prod.snd_sub,h₅,h₆,Pi.sub_apply,loadDiff,h₇,h₈,hx,hy] at h₁ h₂ ⊢
  have hχ : (exterior g).indicator (fun _ => (1:ℝ)) ξ ∈ Icc (0:ℝ) 1 := by
    by_cases h : ξ ∈ exterior g <;> simp [h]
  exact load_increment_error w.ep w.bp hw.small hc hχ hq h₁ h₂ hs

end Datum.Well
end HeatSelection.Switch
