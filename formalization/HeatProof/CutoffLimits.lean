module

public import HeatProof.NestedParameters

/-!
# Uniform parameter control for the actual localized equation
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
namespace Datum
variable {D : Datum g} {δ a τ : ℝ} {d : Decay D}


theorem adjust_lim (D : Datum g) :
    Tendsto (fun z => z.2.params.adjust) D.localizing (𝓝 0) := by
  have hh := ((D.level_lim.const_sub D.threshold).smul_const D.mulN).add
    (D.beta_lim.smul_const (outside g))
  rw [sub_self,zero_smul ℝ D.mulN,zero_smul ℝ (outside g),zero_add] at hh
  exact hh

theorem L_lim (D : Datum g) :
    Tendsto (fun z => z.2.params.L z.1) D.localizing (𝓝 0) := by
  have hh := (D.epsilon_lim.neg.abs.mul_const 1).add ((D.adjust_lim.norm.add
    (D.level_lim.abs.mul (((D.radius_lim.const_mul 3).mul D.radius_lim).const_mul ‖D.mulN‖))).add
    (D.epsilon_lim.abs.mul_const 3))
  simpa only [Params.L,Params.costateL,Well.params,neg_zero,norm_zero,abs_zero,mul_zero,
    zero_mul,zero_add] using hh

theorem K_lim (D : Datum g) :
    Tendsto (fun z => z.2.params.K z.1) D.localizing (𝓝 0) := by
  have hh := (D.epsilon_lim.neg.abs.mul_const 1).add (((D.level_lim.abs.mul
    ((D.radius_lim.const_mul 3).const_mul ‖D.mulN‖)).const_add 0).add
    (D.epsilon_lim.abs.mul_const 9))
  simpa only [Params.K,Params.costateK,Well.params,neg_zero,abs_zero,mul_zero,
    zero_mul,zero_add] using hh

theorem small_multiple (D : Datum g) (c : ℝ) :
    ∀ᶠ z in D.localizing, c*z.2.params.L z.1 ≤ 1/2 := by
  have he := D.L_lim.const_mul c
  rw [mul_zero] at he
  exact (he.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).mono fun _ h => h.le

theorem fitted_lim (d : Decay D) (hδ : 0 < δ) (ht : 2*δ ≤ d.k) :
    ∀ᶠ z in D.localizing, z.2.Fitted d z.1 δ := by
  filter_upwards [D.radius_pos,D.radius_lim.eventually_lt_const one_pos,
    D.small_multiple (d.coeff δ),D.small_multiple (d.coeff (2*δ)),D.contains_lim] with z ha h₀ h₁ h₂ h₃
  exact ⟨⟨ha,h₀.le,hδ,ht,h₁,h₂⟩,h₃⟩

theorem tracking_lim (d : Decay D) (δ : ℝ) (ht : 0 < τ) (hk : τ ≤ d.k) :
    ∀ᶠ z in D.localizing, ∀ h : z.2.Fitted d z.1 δ, h.graph.Tracks τ := by
  filter_upwards [D.small_multiple (d.localCoeff τ*(1+Sheet.slopeFactor d δ*‖coords D‖))]
    with z he h
  exact ⟨ht,hk,by rw [mul_assoc] at he;exact he⟩

theorem slow_lim (D : Datum g) (hδ : 0 < δ) :
    ∀ᶠ z in D.localizing, ∀ i, D.Root (z.2.V i) (z.2.rate i) ∧ z.2.rate i ≤ δ := by
  apply ForSmall.nested (Q := fun w : D.Well => ∀ i, D.Root (w.V i) (w.rate i) ∧ w.rate i ≤ δ)
  apply forSmall
  intro w h
  have he (i) := (h.roots i).and ((h.rate_small i).eventually_lt_const hδ)
  filter_upwards [he true,he false] with n hn hk i
  cases i
  · exact ⟨hk.1,hk.2.le⟩
  exact ⟨hn.1,hn.2.le⟩

end Datum
end HeatSelection.Switch
