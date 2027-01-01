module

public import HeatProof.Stationary

/-!
# The resolvent and Yosida regularization of the semilinear Dirichlet graph
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {ε : ℝ}

def resolve (hp : Model P) (he : 0 < ε) (x : H g) : H g :=
  (hp.solve_shifted (inv_nonneg.mpr he.le) (ε⁻¹ • x)).choose

def yosida (hp : Model P) (he : 0 < ε) (x : H g) : H g :=
  ε⁻¹ • (x - resolve hp he x)

theorem resolve_graph (hp : Model P) (he : 0 < ε) (x : H g) :
    Drift P (resolve hp he x) (yosida hp he x) := by
  rw [yosida,smul_sub]
  exact (hp.solve_shifted (inv_nonneg.mpr he.le) (ε⁻¹ • x)).choose_spec

theorem resolve_add (hp : Model P) (he : 0 < ε) (x : H g) :
    resolve hp he x + ε • yosida hp he x = x := by
  rw [yosida,smul_inv_smul₀ he.ne',add_sub_cancel]

theorem Drift.nonnegative {a b f h : H g} (ha : Drift P a f) (hb : Drift P b h)
    (hp : Model P) : 0 ≤ ⟪a-b,f-h⟫_ℝ :=
  (mul_nonneg (gap_pos hp.geometry).le (sq_nonneg _)).trans (ha.monotone hb hp)

theorem resolvent_nonneg (hp : Model P) (he : 0 < ε) (x y : H g) :
    0 ≤ ⟪resolve hp he x - resolve hp he y, yosida hp he x - yosida hp he y⟫_ℝ :=
  (resolve_graph hp he x).nonnegative (resolve_graph hp he y) hp

theorem resolvent_diff (hp : Model P) (he : 0 < ε) (x y : H g) :
    x-y = (resolve hp he x - resolve hp he y) + ε • (yosida hp he x - yosida hp he y) := by
  rw [smul_sub,sub_add_sub_comm,resolve_add,resolve_add]

theorem resolve_firm (hp : Model P) (he : 0 < ε) (x y : H g) :
    ‖resolve hp he x - resolve hp he y‖ ^ 2 ≤
      ⟪resolve hp he x - resolve hp he y,x-y⟫_ℝ := by
  rw [resolvent_diff hp he x y,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (mul_nonneg he.le (resolvent_nonneg hp he x y))

theorem yosida_firm (hp : Model P) (he : 0 < ε) (x y : H g) :
    ε * ‖yosida hp he x - yosida hp he y‖ ^ 2 ≤
      ⟪x-y, yosida hp he x - yosida hp he y⟫_ℝ := by
  rw [resolvent_diff hp he x y,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_left (resolvent_nonneg hp he x y)

theorem resolve_lipschitz (hp : Model P) (he : 0 < ε) : LipschitzWith 1 (resolve hp he) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  rcases (norm_nonneg (resolve hp he x - resolve hp he y)).eq_or_lt with hn|hn
  · rw [← hn];exact norm_nonneg _
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [← sq]
  exact (resolve_firm hp he x y).trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))

theorem yosida_lipschitz (hp : Model P) (he : 0 < ε) :
    LipschitzWith ⟨ε⁻¹,(inv_pos.mpr he).le⟩ (yosida hp he) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  change ‖yosida hp he x - yosida hp he y‖ ≤ ε⁻¹ * ‖x-y‖
  rw [le_inv_mul_iff₀ he]
  rcases (norm_nonneg (yosida hp he x - yosida hp he y)).eq_or_lt with hn|hn
  · rw [← hn,mul_zero];exact norm_nonneg _
  apply (mul_le_mul_iff_left₀ hn).mp
  rw [mul_assoc,← sq]
  exact (yosida_firm hp he x y).trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))

theorem resolve_eq (hp : Model P) (he : 0 < ε) {a f : H g} (hd : Drift P a f) :
    resolve hp he (a + ε • f) = a := by
  let b := resolve hp he (a + ε • f)
  have hd' : Drift P b (ε⁻¹ • (a + ε • f - b)) := resolve_graph hp he _
  have h := hd'.nonnegative hd hp
  rw [show ε⁻¹ • (a + ε • f - b) - f = -(ε⁻¹ • (b-a)) by
    rw [add_sub_right_comm,smul_add,inv_smul_smul₀ he.ne',add_sub_cancel_right,
      ← smul_neg,neg_sub],inner_neg_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right (neg_nonneg.mp h) (inv_pos.mpr he)) (sq_nonneg _))))

theorem resolve_zero (hp : Model P) (he : 0 < ε) : resolve hp he 0 = 0 := by
  simpa using resolve_eq hp he (Drift.zero hp)

theorem yosida_eq (hp : Model P) (he : 0 < ε) {a f : H g} (hd : Drift P a f) :
    yosida hp he (a + ε • f) = f := by
  rw [yosida,resolve_eq hp he hd,add_sub_cancel_left,inv_smul_smul₀ he.ne']

theorem yosida_zero (hp : Model P) (he : 0 < ε) : yosida hp he 0 = 0 := by
  simp only [yosida,resolve_zero,sub_zero,smul_zero]

theorem yosida_mono (hp : Model P) (he : 0 < ε) (x y : H g) :
    0 ≤ ⟪x-y, yosida hp he x - yosida hp he y⟫_ℝ :=
  (mul_nonneg he.le (sq_nonneg _)).trans (yosida_firm hp he x y)

end HeatSelection
