module

public import HeatProof.ShiftedEvolution

/-!
Both integrated Dirichlet equations for every finite global minimizer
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
variable {D : Datum g} (w : D.Well) {T R s t : ℝ} {x : H g} {y p : Path g} {u : Input g}


variable {w} (h : System w.model T x u y p R)
include h

theorem opt_cont : ContinuousOn (w.optPath y p) (Icc 0 T) :=
  h.state.2.2.1.prodMk (continuousOn_const.sub h.adj.1)

theorem opt_state :
    LinearHeat T (w.optPath y p 0).1 (firstPart (w.params.rhs ∘ w.optPath y p))
      (firstPart (w.optPath y p)) := by
  refine ⟨h.state.1,dt_memLp (w.params.rhs_cont.comp_continuousOn (opt_cont h)).fst _,
    (opt_cont h).fst,rfl,?_⟩
  intro s hs ht
  obtain ⟨v,l,F,hd,_,he⟩ := h.state.balance D.hg hs ht le_rfl
  refine ⟨v,l,hd,?_⟩
  filter_upwards [he,ae_mono (dt_mono hs.le le_rfl) h.input] with t hh hu
  have hF : F t = y t + w.ε • Shape (y t) := by
    apply Lp.ext
    filter_upwards [hh.1,Shape_ae (y t),Lp.coeFn_add (y t) (w.ε • Shape (y t)),
      Lp.coeFn_smul w.ε (Shape (y t))] with ξ he hs ha hm
    rw [ha,Pi.add_apply,hm,Pi.smul_apply,smul_eq_mul,hs]
    exact he
  have he' := hh.2
  rw [hF,force,← w.input_eq hu] at he'
  rw [firstPart,Function.comp_apply,w.params.rhs_eq]
  change v t = l t + (inject D.hg (cut (du_le_dx D.hg) (w.terminal-p t)) - y t - w.ε • Shape (y t))
  rw [← he']
  abel

theorem opt_back :
    LinearHeat T (w.optPath y p T).2 (-(backwards T (lastPart (w.params.rhs ∘ w.optPath y p))))
      (backwards T (lastPart (w.optPath y p))) := by
  obtain ⟨l,hl,he⟩ := w.terminal_eq
  obtain ⟨_,_,v,k,hv,hh⟩ := h.adj
  have hd : Derivatives 0 T (fun _ => w.terminal) 0 (fun _ => l) :=
    ⟨MemLp.zero,memLp_const _,by simp,Eventually.of_forall fun _ => hl⟩
  have hx := (hd.sub hv).reverse_full
  refine ⟨h.state.1,dt_memLp (backwards_cont
    (w.params.rhs_cont.comp_continuousOn (opt_cont h)).snd).neg _,
    hx.primitive.continuous h.state.1,backwards_start _ _,?_⟩
  intro s hs _
  refine ⟨_,_,hx.restrict hs.le le_rfl,?_⟩
  filter_upwards [ae_mono (dt_mono hs.le le_rfl)
    ((backwards_whole T).quasiMeasurePreserving.ae hh)] with t ht
  simp only [Pi.neg_apply,backwards,Pi.sub_apply,zero_sub,neg_neg,lastPart,
    Function.comp_apply]
  exact (he _ _ _ _ ht).trans (sub_eq_add_neg _ _)

theorem opt_motion : w.params.Motion (Icc 0 T) (w.optPath y p) :=
  Arc.from_heat D.hg (opt_cont h) (w.params.rhs_cont.comp_continuousOn (opt_cont h))
    (opt_state h) (opt_back h)

end Datum.Well
end HeatSelection.Switch
