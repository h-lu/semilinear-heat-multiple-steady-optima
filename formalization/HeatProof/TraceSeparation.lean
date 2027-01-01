module

public import HeatProof.ShiftSeparation

/-!
# Transferring quantitative separation to the limiting position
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
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}


open Well
variable {C : ℝ}

def Gap (C r : ℝ) (u v : H g) :=
  ∀ᵐ ξ ∂dx g, r ≤ u ξ-v ξ ∧ u ξ-v ξ ≤ C*r

theorem Gap.normalized (h : Gap C r u v) (hr : 0 < r) :
    ones g ≤ r⁻¹ • (u-v) ∧ BoundedBy (r⁻¹ • (u-v)) C := by
  have hh : ∀ᵐ ξ ∂dx g, 1 ≤ (r⁻¹ • (u-v)) ξ ∧ (r⁻¹ • (u-v)) ξ ≤ C := by
    filter_upwards [h,Lp.coeFn_smul r⁻¹ (u-v),Lp.coeFn_sub u v] with ξ hi he hs
    rw [he,Pi.smul_apply,smul_eq_mul,hs,Pi.sub_apply,one_le_inv_mul₀ hr,inv_mul_le_iff₀ hr,
      mul_comm r C]
    exact hi
  refine ⟨(Lp.coeFn_le _ _).mp ?_,?_⟩
  · filter_upwards [hh,ones_ae (g := g)] with ξ hi he
    rw [he]
    exact hi.1
  filter_upwards [hh] with ξ hi
  rw [abs_of_nonneg (zero_le_one.trans hi.1)]
  exact hi.2

namespace Prepared
variable {P} (h : P.Prepared w)

def sigma (u : H g) := (h.trace u).1

theorem sigma_norm (hu : BoundedBy u K) : ‖h.trace u‖ = |h.sigma u| := by
  have he := h.trace_incoming hu
  have hv := h.flat.zero_slope (show |(h.trace u).1| ≤ h.h.extent from
    (norm_fst_le _).trans he.inside) (show |(h.trace u).2| ≤ h.h.extent from
      (norm_snd_le _).trans he.inside) he.energy.le
  have hs : opening P.m P.η h.h.extent ≤ 1 :=
    P.slope.trans ((min_le_left _ _).trans (by norm_num))
  exact max_eq_left (hv.trans (mul_le_of_le_one_left (abs_nonneg _) hs))

theorem sigma_bound (hu : BoundedBy u K) (hv : BoundedBy v K) :
    |h.sigma u-h.sigma v| ≤ lip P*‖u-v‖ :=
  (norm_fst_le (h.trace u-h.trace v)).trans (h.trace_lip hu hv)

theorem separation (hs : P.Separates C A w) (hu : BoundedBy u K) (hv : BoundedBy v K)
    (hr : 0 < r) (hg : Gap C r u v) (hx : |h.sigma u| ≤ P.R/2)
    (hy : |h.sigma v| ≤ P.R/2) : r*A ≤ |h.sigma u-h.sigma v| := by
  obtain ⟨hc,hd⟩ := hg.normalized hr
  have hu' := (h.sigma_norm hu).trans_lt (hx.trans_lt (half_lt_self P.rpos))
  have hv' := (h.sigma_norm hv).trans_lt (hy.trans_lt (half_lt_self P.rpos))
  rw [show |h.sigma u-h.sigma v| = ‖h.trace u-h.trace v‖ from
    (h.narrow.horizontal h.flat (h.trace_incoming hu) (h.trace_incoming hv) hu'.le hv'.le).symm]
  by_contra! hn
  obtain ⟨δ,hδ,hj⟩ := Metric.continuousAt_iff.mp (show ContinuousAt
    (fun q : Spectral.Phase × Spectral.Phase => ‖q.1-q.2‖) (h.trace u,h.trace v) by fun_prop)
    _ (sub_pos.mpr hn)
  have near (x : Spectral.Phase) (hx : ‖x‖ < P.R) :
      {y | ‖y‖ < P.R ∧ dist y x < δ} ∈ 𝓝 x :=
    inter_mem ((continuous_norm.tendsto x).eventually (gt_mem_nhds hx)) (Metric.ball_mem_nhds x hδ)
  obtain ⟨T,hf,hx',hy',ht,hm,hT⟩ := (h.frames.and ((h.around hu (near _ hu') univ_mem).and
    ((h.around hv (near _ hv') univ_mem).and ((hs h).and
      (((P.remote_lim.comp (P.span_lim w)).eventually_le_const hr).and
        (eventually_ge_atTop (0:ℝ))))))).exists
  obtain ⟨X,i,hi⟩ := w.best_exists P.nn hu hT
  obtain ⟨Y,j,hj'⟩ := w.best_exists P.nn hv hT
  have h₁ := (hx' X (hf X i) hi).1
  have h₂ := (hy' Y (hf Y j) hj').1
  have he : (deltaPath r⁻¹ X Y 0).1 = r⁻¹ • (u-v) := by
    rw [deltaPath,Prod.smul_fst,Prod.fst_sub,hi,hj']
  have hl := ht (hf X i) (hf Y j) hr hm h₁.1.le h₂.1.le (he.symm ▸ hc) (he.symm ▸ hd)
  have hh := hj (x := (h.left T X,h.left T Y)) (by rw [Prod.dist_eq];exact max_lt h₁.2 h₂.2)
  rw [Real.dist_eq] at hh
  linarith only [hl,(abs_lt.mp hh).2]

end Prepared

end Settings

end Datum
end HeatSelection.Switch
