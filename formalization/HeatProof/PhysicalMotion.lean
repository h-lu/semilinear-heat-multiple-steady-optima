module

public import HeatProof.TerminalTrace

/-!
Continuous equations for the unmodified state and shifted adjoint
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
namespace Datum.Params
variable {D : Datum g} (p : Params D) {S I : Set ℝ} {X Z : ℝ → E g} {x y : E g} {s t T K : ℝ}


theorem mult_cont : Continuous (fun x : E g => multSlope x.1 x.2) := by
  let Q : Coefficient 2 := ⟨fun t => slope t+1,slope_lip.continuous.add continuous_const,
    fun t => by
      have ha := abs_le.mp (slope_bound t)
      exact ⟨by linarith only [ha],by linarith only [ha]⟩⟩
  convert Q.continuous.sub continuous_snd using 1
  funext x
  apply Lp.ext
  filter_upwards [multSlope_ae x.1 x.2,Q.act_ae x.1 x.2,Lp.coeFn_sub (Q.act x.1 x.2) x.2]
    with ξ ha hb hc
  rw [ha,Pi.sub_apply,hc,Pi.sub_apply,hb]
  change _ = (slope (x.1 ξ)+1)*x.2 ξ-x.2 ξ
  ring

theorem load_cont : Continuous p.load :=
  (((continuous_const (y := p.l)).smul (D.mulN.continuous.comp
    ((slope_lip.continuous_compLp slope_zero).comp continuous_fst))).sub
      ((continuous_const (y := p.β)).smul ((outside g).continuous.comp continuous_fst))).sub
        ((continuous_const (y := p.ε)).smul mult_cont)

theorem force_cont : Continuous p.force :=
  ((continuous_const (y := p.ε)).smul (shape_cont.comp continuous_fst)).neg.prodMk
    (((continuous_const (y := D.threshold)).smul (D.mulN.continuous.comp continuous_fst)).sub p.load_cont)

theorem rhs_cont : Continuous p.rhs := D.ref.continuous.add p.force_cont

theorem load_ae (x : E g) : ∀ᵐ ξ ∂dx g,
    p.load x ξ = p.l*D.N ξ*slope (x.1 ξ) -
      p.β*((exterior g).indicator (fun _ => 1) ξ)*x.1 ξ - p.ε*slope (x.1 ξ)*x.2 ξ := by
  filter_upwards [Lp.coeFn_sub (p.l • D.mulN (Slope x.1) - p.β • outside g x.1)
    (p.ε • multSlope x.1 x.2),Lp.coeFn_sub (p.l • D.mulN (Slope x.1)) (p.β • outside g x.1),
    Lp.coeFn_smul p.l (D.mulN (Slope x.1)),Lp.coeFn_smul p.β (outside g x.1),
    Lp.coeFn_smul p.ε (multSlope x.1 x.2),multSlope_ae x.1 x.2,outside_ae g x.1,
    D.mulN_ae (Slope x.1),Slope_ae x.1] with ξ ha hb hc hd he hf hh hj hk
  simp only [load,ha,hb,Pi.sub_apply,hc,hd,he,Pi.smul_apply,smul_eq_mul,hf,hh,hj,hk,mul_assoc]

def Motion (S : Set ℝ) (X : ℝ → E g) := Arc 0 S X (p.rhs ∘ X)

theorem motion_iff : p.Motion S X ↔ Arc D.ref S X (p.force ∘ X) := by
  constructor
  · intro h
    apply (Arc.move h D.ref).congr (fun _ _ => rfl)
    intro t _
    simp [rhs]
  intro h
  simpa only [Motion,sub_zero,rhs,Function.comp_def] using h.move 0

end Datum.Params
end HeatSelection.Switch
