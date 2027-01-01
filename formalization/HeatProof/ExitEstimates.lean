module

public import HeatProof.EntryEstimates

/-!
# Unscaled late-cut comparison under the common free terminal condition
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

variable {τ L U K T M R : ℝ} {X Y : ℝ → E g} {z : ℝ → Spectral.Phase}

variable {θ A B : ℝ}

open PrincipalHeat
variable {p : Mode g} {c e : ℝ}


structure EndPair (h : Patch m w d a δ) (p : Mode g) (K L τ θ s R : ℝ)
    (X Y : ℝ → E g) (x y : Spectral.Phase) : Prop where
  pair : h.Together τ θ s X Y x y R
  terminal : (X (p.lag w+L)).2 = (Y (p.lag w+L)).2
  variation : ∀ z : ℝ, ∃ F, Variation D K w.ε (Icc s (p.lag w+L)) (fun t => z • (X t-Y t)) F

theorem end_of_shots (p : Mode g) (i : w.Shot K T X) (j : w.Shot K U Y) (hw : w.Slim)
    (ht : 0 ≤ late p w L T+s) (hu : 0 ≤ late p w L U+s)
    (hk : h.Together τ θ s (fun t => X (late p w L T+t)) (fun t => Y (late p w L U+t)) x y R) :
    h.EndPair p K L τ θ s R (fun t => X (late p w L T+t)) (fun t => Y (late p w L U+t)) x y := by
  refine ⟨hk,?_,fun z => i.variation j hw ?_ ?_ z⟩
  · rw [show late p w L T+(p.lag w+L)=T by unfold late;ring,
      show late p w L U+(p.lag w+L)=U by unfold late;ring,i.adjoint,j.adjoint]
  · intro t h'
    exact ⟨by linarith only [ht,h'.1],by unfold late;linarith only [h'.2]⟩
  intro t h'
  exact ⟨by linarith only [hu,h'.1],by unfold late;linarith only [h'.2]⟩

namespace EndPair
variable {h} (i : h.EndPair p K L τ θ s R X Y x y)
include i

def sample (hm : R < max ‖X 0-Y 0‖ ‖x-y‖) : Sample m d a δ τ θ :=
  let hp := i.pair.nonneg.trans_lt hm
  ⟨w,h,X,Y,x,y,s,R,i.pair,_,inv_pos.mpr hp,
    (inv_mul_le_one₀ hp).mpr (le_max_left _ _),
    (inv_mul_le_one₀ hp).mpr (le_max_right _ _),(inv_mul_le_one₀ hp).mpr hm.le⟩

theorem ends (hm : R < max ‖X 0-Y 0‖ ‖x-y‖) : (i.sample hm).Ends K L p := by
  have hp := i.pair.nonneg.trans_lt hm
  refine ⟨i.variation _,?_,?_⟩
  · simp only [Sample.J,sample,Prod.smul_snd,Prod.snd_sub,i.terminal,sub_self,smul_zero]
  rw [Sample.J_norm,Sample.Z_zero,norm_smul_of_nonneg (i.sample hm).pos.le]
  simp only [sample]
  rcases max_choice ‖X 0-Y 0‖ ‖x-y‖ with he|he
  · left
    rw [he] at hp ⊢
    exact inv_mul_cancel₀ hp.ne'
  right
  rw [he] at hp ⊢
  exact inv_mul_cancel₀ hp.ne'

end EndPair

def RegularExit (h : Patch m w d a δ) (p : Mode g) (K L τ θ A c e : ℝ) :=
  ∀ ⦃s R X Y x y⦄, h.EndPair p K L τ θ s R X Y x y → s ≤ -A →
    ‖x‖+innerSize b d δ a τ ≤ h.extent → 2*c ≤ |(h.dynamics x).1| →
    |h.energy x| ≤ e → |h.energy y| ≤ e →
    max ‖X 0-Y 0‖ ‖x-y‖ ≤ R+|h.energy x-h.energy y|/e

theorem regular_exit_small (m : Margin b) (d : Decay D) (a τ : ℝ) (p : Mode g)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (ht : δ < θ) (hc : 0 < c) :
    ∃ A e : ℝ, 0 < A ∧ 0 < e ∧ ForSmall (D := D) (fun w =>
      ∀ h : Patch m w d a δ, ∀ η, h.Flat η → h.RegularExit p K L τ θ A c e) := by
  obtain ⟨A,e,hA,he,hh⟩ := Sample.exit_energy m d a τ p hK hL ht hc
  refine ⟨A,e,hA,he,e,he,?_⟩
  intro w hw h η f s R X Y x y i hs hx hy hq hr
  rcases le_or_gt (max ‖X 0-Y 0‖ ‖x-y‖) R with hm|hm
  · exact hm.trans (le_add_of_nonneg_right (by positivity))
  have hp := i.pair.nonneg.trans_lt hm
  have hf := hh (i.sample hm) hw hs (i.ends hm) ⟨⟨η,f⟩,hx,hy⟩ hq hr
  change e ≤ (max ‖X 0-Y 0‖ ‖x-y‖)⁻¹*|h.energy x-h.energy y| at hf
  rw [le_inv_mul_iff₀ hp,← le_div_iff₀ he] at hf
  exact hf.trans (le_add_of_nonneg_left i.pair.nonneg)

end Datum.Bounds.Patch
end HeatSelection.Switch
