module

public import HeatProof.EntryPair

/-!
# Initial comparison bounds in unscaled variables for independently chosen horizons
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


def Angle (h : Patch m w d a δ) (K L τ θ A c : ℝ) :=
  ∀ ⦃s R X Y x y⦄, h.Entry K L τ θ s R X Y x y → A ≤ s → ‖x‖ ≤ c → ‖y‖ ≤ c →
    EntryBound L X Y x y (R + (‖(X 0).1-(Y 0).1‖+|x.2-y.2|)/c)

def RegularEntry (h : Patch m w d a δ) (K L τ θ A c e : ℝ) :=
  ∀ ⦃s R X Y x y⦄, h.Entry K L τ θ s R X Y x y → A ≤ s →
    ‖x‖+innerSize b d δ a τ ≤ h.extent → 2*c ≤ |(h.dynamics x).1| →
    EntryBound L X Y x y (R + (‖(X 0).1-(Y 0).1‖+|h.energy x-h.energy y|)/e)

theorem angle_small (m : Margin b) (d : Decay D) (a τ : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (ht : δ < θ) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ForSmall (D := D) (fun w =>
      ∀ h : Patch m w d a δ, h.Angle K L τ θ A c) := by
  obtain ⟨A,c,hA,hc,hh⟩ := Sample.angle m d a τ hK hL ht
  refine ⟨A,c,hA,hc,c,hc,?_⟩
  intro w hw h s R X Y x y i hs hx hy
  obtain ⟨M,hb,hn⟩ := i.maximum
  apply hb.mono
  rcases le_or_gt M R with hm|hm
  · exact hm.trans (le_add_of_nonneg_right (by positivity))
  have hp := i.pair.nonneg.trans_lt hm
  have he := hh (i.sample hb hm) hw hs (i.starts hb hm hn) hx hy
  rw [i.sample_start,Sample.Z_zero,Prod.smul_fst,Prod.fst_sub,Prod.smul_snd,Prod.snd_sub,
    smul_eq_mul,norm_smul_of_nonneg (inv_pos.mpr hp).le,abs_mul,
    abs_of_pos (i.sample hb hm).pos] at he
  change c ≤ M⁻¹*‖(X 0).1-(Y 0).1‖+M⁻¹*|x.2-y.2| at he
  rw [← mul_add,le_inv_mul_iff₀ hp,← le_div_iff₀ hc] at he
  exact he.trans (le_add_of_nonneg_left i.pair.nonneg)

theorem regular_entry_small (m : Margin b) (d : Decay D) (a τ : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (ht : δ < θ) (hc : 0 < c) :
    ∃ A e : ℝ, 0 < A ∧ 0 < e ∧ ForSmall (D := D) (fun w =>
      ∀ h : Patch m w d a δ, ∀ η, h.Flat η → h.RegularEntry K L τ θ A c e) := by
  obtain ⟨A,e,hA,he,hh⟩ := Sample.entry_energy m d a τ hK hL ht hc
  refine ⟨A,e,hA,he,e,he,?_⟩
  intro w hw h η f s R X Y x y i hs hx hy
  obtain ⟨M,hb,hn⟩ := i.maximum
  apply hb.mono
  rcases le_or_gt M R with hm|hm
  · exact hm.trans (le_add_of_nonneg_right (by positivity))
  have hp := i.pair.nonneg.trans_lt hm
  have hf := hh (i.sample hb hm) hw hs (i.starts hb hm hn) ⟨⟨η,f⟩,hx,hy⟩
  rw [i.sample_start,Prod.smul_fst,Prod.fst_sub,norm_smul_of_nonneg (inv_pos.mpr hp).le] at hf
  change e ≤ M⁻¹*‖(X 0).1-(Y 0).1‖+M⁻¹*|h.energy x-h.energy y| at hf
  rw [← mul_add,le_inv_mul_iff₀ hp,← le_div_iff₀ he] at hf
  exact hf.trans (le_add_of_nonneg_left i.pair.nonneg)

end Datum.Bounds.Patch
end HeatSelection.Switch
