module

public import HeatProof.ScalarPencil

/-!
# Exact even scalar equation for the pair of small real eigenvalues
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
variable (D : Datum g) {X Y Z F : E g} {V : Mat g} {r s t : ℝ}


variable {D}

theorem OK.pair (h : D.OK V s) (k : D.OK V t) (hv : Symplectic V) :
    D.scalar V t - D.scalar V s = -(s+t)*symp (D.branch V s) (D.branch V t) := by
  have he := hv h.branch_graph k.branch_graph
  rw [symp_add,symp_smul,symp_smul,symp_add,symp_smul,symp_smul,← D.read_eq,← D.read_eq,
    symp_skew (D.branch V t) (D.branch V s)] at he
  unfold scalar at he ⊢
  linarith only [he]

theorem OK.pair_divide (h : D.OK V s) (k : D.OK V t) :
    symp (D.branch V s) (D.branch V t) = (t-s)*D.curvature V s t := by
  have he := congrArg (symp (D.branch V s)) (h.divide k)
  rw [symp_sub,symp_self,sub_zero,symp_smul] at he
  exact he

theorem OK.even (h : D.OK V s) (k : D.OK V (-s)) (hv : Symplectic V) :
    D.scalar V (-s) = D.scalar V s := by
  have he := h.pair k hv
  rwa [add_neg_cancel,neg_zero,zero_mul,sub_eq_zero] at he

theorem OK.evaluate (h : D.OK V 0) (k : D.OK V t) (hv : Symplectic V) :
    D.scalar V t = D.scalar V 0 - t^2*D.curvature V 0 t := by
  have he := h.pair k hv
  rw [h.pair_divide k] at he
  linarith only [he]

theorem branch_limit {ι : Type} {l : Filter ι} {A : ι → Mat g} {u : ι → ℝ}
    (h : Tendsto A l (𝓝 D.ref)) (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun i => D.branch (A i) (u i)) l (𝓝 D.axisPair) := by
  have hh := (D.cont_branch D.ok_ref).tendsto.comp (h.prodMk_nhds hu)
  simpa only [Function.comp_def,D.branch_ref] using hh

theorem vector_limit {ι : Type} {l : Filter ι} {A : ι → Mat g} {u v : ι → ℝ}
    (h : Tendsto A l (𝓝 D.ref)) (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun i => D.slopeVector (A i) (u i) (v i)) l (𝓝 D.conjugate) := by
  rw [conjugate,slopeVector,D.branch_ref]
  have ht := (D.cont_resolvent D.ok_ref).tendsto.comp (h.prodMk_nhds hu)
  have ha : Continuous (fun p : Mat g × E g => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hh := (ha.tendsto _).comp (ht.prodMk_nhds (branch_limit h hv))
  simpa only [Function.comp_def,slopeVector] using hh

theorem curvature_limit {ι : Type} {l : Filter ι} {A : ι → Mat g} {u v : ι → ℝ}
    (h : Tendsto A l (𝓝 D.ref)) (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun i => D.curvature (A i) (u i) (v i)) l (𝓝 D.inertia) := by
  rw [inertia,curvature,D.branch_ref]
  have hh := (symp_cont.tendsto _).comp ((branch_limit h hu).prodMk_nhds (vector_limit h hu hv))
  simpa only [Function.comp_def,curvature,slopeVector,conjugate] using hh

end Datum
end HeatSelection.Switch
