module

public import HeatProof.Visit

/-!
# Signed arrival prices and approximations with the exact initial state
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}
variable {V : ℕ → Input g} {Y : ℕ → Path g} {X : ℕ → H g} {Durs q : ℕ → ℝ}

theorem Heat.arrival_le (hy : Heat P T x u y) {η : ℝ} (h : dist (y T) c < η) :
    arrival P x c η ≤ (excess P T u y : EReal) :=
  sInf_le ⟨T,u,y,hy,by rwa [← dist_eq_norm],rfl⟩

theorem arrival_le_d (P : Problem g) (x c : H g) {η : ℝ} (h : 0 < η) :
    arrival P x c η ≤ d P x c := le_iSup₂ (f := fun ε (_ : 0 < ε) => arrival P x c ε) η h

theorem Model.price_lower (hp : Model P) (x c : H g) :
    ∃ m : ℝ, (m : EReal) ≤ d P x c := by
  obtain ⟨M,_,hM⟩ := hp.reduced_bound ‖x‖
  refine ⟨-M, le_trans ?_ (arrival_le_d P x c one_pos)⟩
  apply le_sInf
  rintro v ⟨T,u,y,hy,_,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (((abs_le.mp (hM hy.1 le_rfl)).1).trans
    (sub_le_sub_right (hy.value_le hp) _))

theorem price_approx {r : ℝ} (hd : d P x c ≤ (r:EReal)) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ T u y, Heat P T x u y ∧ dist (y T) c < η ∧ excess P T u y < r+ε := by
  have h : arrival P x c η < ((r+ε:ℝ) : EReal) :=
    ((arrival_le_d P x c hη).trans hd).trans_lt
      (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε))
  obtain ⟨_,⟨T,u,y,hy,hy',rfl⟩,he⟩ := sInf_lt_iff.mp h
  exact ⟨T,u,y,hy,by rwa [dist_eq_norm],EReal.coe_lt_coe_iff.mp he⟩

theorem price_upper {r : ℝ} (hy : ∀ n, Heat P (Durs n) x (V n) (Y n))
    (hc : Tendsto (fun n => Y n (Durs n)) atTop (𝓝 c)) (hq : Tendsto q atTop (𝓝 r))
    (he : ∀ᶠ n in atTop, excess P (Durs n) (V n) (Y n) ≤ q n) :
    d P x c ≤ (r:EReal) := by
  refine iSup₂_le fun η hη => ge_of_tendsto (EReal.tendsto_coe.mpr hq) ?_
  filter_upwards [Metric.tendsto_nhds.mp hc η hη,he] with n hn h
  exact ((hy n).arrival_le hn).trans (EReal.coe_le_coe_iff.mpr h)

theorem Model.critical_sequence (hp : Model P) (hc : c ∈ critical P) :
    ∃ (L : ℕ → ℝ) (V : ℕ → Input g) (Y : ℕ → Path g),
      Tendsto L atTop atTop ∧ (∀ n, 1 ≤ L n ∧ Loop P (L n) (V n) (Y n) ∧
        excess P (L n) (V n) (Y n) ≤ 1) ∧
      Tendsto (fun n => excess P (L n) (V n) (Y n)) atTop (𝓝 0) ∧
      Tendsto (fun n => Y n 0) atTop (𝓝 c) := by
  choose L V Y hL hy he hd using fun n : ℕ => hp.long_loop hc (n:ℝ) (Interpolation.mesh_pos n)
  exact ⟨L,V,Y,tendsto_atTop_mono (fun n => (le_max_right _ _).trans (hL n))
      tendsto_natCast_atTop_atTop,
    fun n => ⟨(le_max_left _ _).trans (hL n),hy n,(he n).trans (Interpolation.mesh_le n)⟩,
    squeeze_zero (fun n => (hy n).excess_nonneg hp) he Interpolation.mesh_tendsto,
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le)
      Interpolation.mesh_tendsto)⟩

theorem Model.price_finite (hp : Model P) (hc : c ∈ critical P) (x : H g) :
    ∃ r : ℝ, d P x c = (r:EReal) := by
  obtain ⟨m,hm⟩ := hp.price_lower x c
  obtain ⟨L,V,Y,ht,hL,_,h⟩ := hp.critical_sequence hc
  obtain ⟨S,hS,hs⟩ := hp.low_loop_bound
  have h₀ (n : ℕ) := hs (hL n).1 (hL n).2.1 (hL n).2.2
  choose Z hZ _ using fun n => hp.heat_exists (hL n).2.1.1.le x (hL n).2.1.2.1.2.1
  let D := S+‖x‖
  have hd (n : ℕ) : dist (Y n 0) x ≤ D :=
    (dist_le_norm_add_norm _ _).trans (add_le_add_left
      (h₀ n 0 (left_mem_Icc.mpr (hL n).2.1.1.le)) _)
  have hk := ht.const_mul_atTop (gap_pos hp.geometry)
  have hr : Tendsto (fun n => Real.exp (-(gap g*L n))*D) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hk).mul_const D
  have hc' : Tendsto (fun n => Z n (L n)) atTop (𝓝 c) := by
    apply h.congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) _ hr
    intro n
    have hy := (hL n).2.1
    have hi := hy.2.1.contract (hZ n) hp (right_mem_Icc.mpr hy.1.le) EventuallyEq.rfl
    rw [hy.2.2] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (hd n) (Real.exp_pos _).le)
  let A := replayFactor P * (S+‖target hp‖+D)
  have hA : 0 ≤ A := mul_nonneg hp.factor_pos.le (by unfold D; positivity)
  have hu : d P x c ≤ ((1+A*D:ℝ):EReal) := by
    refine price_upper hZ hc' tendsto_const_nhds (Eventually.of_forall fun n => ?_)
    have hi := (hL n).2.1.2.1.replay_upper (hZ n) hp (h₀ n) (hd n)
    have he := (hL n).2.2
    have hi' := hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hd n) hA) _)
    unfold excess at he ⊢
    linarith only [hi',he]
  exact ⟨_,(EReal.coe_toReal (hu.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le hm).ne').symm⟩

end HeatSelection
