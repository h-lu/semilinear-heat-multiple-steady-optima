module

public import HeatProof.Comparison
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Uniqueness, decay and the periodic initial point
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t T : ℝ} {x a : H g} {y z : Path g} {u w : Input g}

theorem Heat.contract (hy : Heat P T x u y) (hz : Heat P T a w z) (hp : Model P)
    (ht : t ∈ Icc 0 T) (he : u =ᵐ[dt 0 t] w) :
    dist (y t) (z t) ≤ Real.exp (-(gap g*t)) * dist x a := by
  have h := hy.contract_sq hz hp ht he
  rw [show 2*gap g*t = gap g*t + gap g*t by ring,Real.exp_add,← sq,← mul_pow] at h
  rw [dist_eq_norm,dist_eq_norm,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  exact (sq_le_sq₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (norm_nonneg _)).mp h

theorem Heat.unique (hy : Heat P T x u y) (hz : Heat P T x w z) (hp : Model P)
    (he : u =ᵐ[dt 0 T] w) : EqOn y z (Icc 0 T) := by
  intro t ht
  have h := hy.contract hz hp ht (ae_mono (dt_mono le_rfl ht.2) he)
  rw [dist_self,mul_zero] at h
  exact dist_le_zero.mp h

theorem Heat.decay (hy : Heat P T x (fun _ => 0) y) (hp : Model P) (ht : t ∈ Icc 0 T) :
    ‖y t‖ ≤ Real.exp (-(gap g*t)) * ‖x‖ := by
  simpa only [dist_zero_right] using
    hy.contract ((Steady.zero hp).heat hp.geometry hy.1) hp ht EventuallyEq.rfl

theorem Loop.unique (hy : Loop P T u y) (hz : Loop P T w z) (hp : Model P)
    (he : u =ᵐ[dt 0 T] w) : EqOn y z (Icc 0 T) := by
  have h := hy.2.1.contract hz.2.1 hp (right_mem_Icc.mpr hy.1.le) he
  rw [hy.2.2,hz.2.2] at h
  have H : y 0 = z 0 := by
    by_contra hne
    exact (not_lt.mpr h) (mul_lt_of_lt_one_left (dist_pos.mpr hne)
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (gap_pos hp.geometry) hy.1))))
  exact hy.2.1.unique (H.symm ▸ hz.2.1) hp he

theorem Loop.gain (hy : Loop P T u y) (hz : Loop P T w z) (hp : Model P) :
    (gap g) ^ 2 * (∫ r, ‖y r-z r‖ ^ 2 ∂dt 0 T) ≤
      ∫ r, ‖u r-w r‖ ^ 2 ∂dt 0 T := by
  have h := hy.2.1.dissipation hz.2.1 hp (right_mem_Icc.mpr hy.1.le)
  rw [hy.2.2,hz.2.2,add_le_add_iff_left] at h
  linarith only [(le_div_iff₀ (gap_pos hp.geometry)).mp h]

/-- Once the initial-value existence argument has been supplied for this input,
the genuine period map has a unique initial state closing the orbit. -/
theorem loop_of_initial_existence (hp : Model P) (hT : 0 < T)
    (hex : ∀ x, ∃ y, Heat P T x u y) : ∃ y, Loop P T u y := by
  choose Y hY using hex
  let F := fun x => Y x T
  let k : NNReal := ⟨Real.exp (-(gap g*T)),(Real.exp_pos _).le⟩
  have hc : ContractingWith k F := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul fun x a => ?_⟩
    · change Real.exp (-(gap g*T)) < 1
      exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (gap_pos hp.geometry) hT))
    · exact (hY x).contract (hY a) hp (right_mem_Icc.mpr hT.le) EventuallyEq.rfl
  let x := hc.fixedPoint F
  have hy := hY x
  have he := hy.2.2.2.1
  exact ⟨Y x,hT,by rw [he];exact hy, hc.fixedPoint_isFixedPt.trans he.symm⟩

end HeatSelection
