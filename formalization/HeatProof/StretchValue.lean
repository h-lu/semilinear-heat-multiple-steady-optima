module

public import HeatProof.StretchCost

/-!
# Two-sided changes of the optimum with a common linear coefficient
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {p q w : Path g} {R K A : ℝ}
variable {d θ M L S : ℝ}

theorem Model.local_stretch (hp : Model P) (hR : 0 ≤ R) (hM : 0 ≤ M) {N : ℝ} (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y v : Path g},
      BoundedBy x R → Heat P T x u y → (∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) →
      StrongEquation P 0 T y (force hp.geometry u) v →
      (∫ r, ‖v r‖^2 ∂dt 0 T) ≤ N*T →
      ∃ Q : ℝ, ∀ d : ℝ, d ∈ Icc (1/2) 2 →
        value P (d*T) x - cost P T u y ≤ (d-1)*Q + C*(d-1)^2*T := by
  let S := stateCap g R (R * ‖ones g‖) M
  obtain ⟨A,D,hA,hD,hb⟩ := hp.backward S
  obtain ⟨L,hL,hl⟩ := hp.taylor_bound S
  have hβ := hp.beta_pos
  have hg := gap_pos hp.geometry
  let B := P.β + 2*A*L + 1
  have hB : 0 ≤ B := by unfold B;positivity
  refine ⟨B*N/(gap g/2)^2+D,by positivity,?_⟩
  intro T x u y v hx hy hu hv hm
  have hS := hy.bounded hp hx.norm_le hx hR hu hM
  obtain ⟨p,q,l,hp',ha,hq⟩ := hb hy.1 hy.2.2.1 hS
  refine ⟨cost P T u y + ∫ r, ⟪p r,v r⟫_ℝ ∂dt 0 T,fun d hd => ?_⟩
  obtain ⟨z,hz,hZ,he⟩ := hp.stretch (lt_of_lt_of_le (by norm_num) hd.1)
    hy.1 hy.2.1 hu hM hx hR
  have hc := hz.cost_bound hy hv hp' hl hL hA hd.1 hd.2 ha hS hZ
  have hj := (hz.gain hy hv hd.1).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) (sq_nonneg _))
  refine (sub_le_sub he (le_refl (cost P T u y))).trans (hc.trans ?_)
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj hB))
    (mul_le_mul_of_nonneg_left hq (sq_nonneg _))).trans_eq ?_
  unfold B
  ring

theorem Model.global_stretch (hp : Model P) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {x : H g}, 1 ≤ T → ‖x‖ ≤ R →
      ∃ Q : ℝ, ∀ d : ℝ, d ∈ Icc (1/2) 2 →
        value P (1+d*T) x - value P (1+T) x ≤ (d-1)*Q + C*(d-1)^2*T := by
  obtain ⟨S,hS,hs⟩ := hp.optimal_smooth R
  obtain ⟨M,hM,hm⟩ := hp.optimal_input_bound R
  obtain ⟨N,hN,hn⟩ := hp.tail_velocity R
  obtain ⟨C,hC,hc⟩ := hp.local_stretch hS hM hN
  refine ⟨C,hC,?_⟩
  intro T x ht hx
  have ht' := zero_le_one.trans ht
  have ht₁ : 1 ≤ 1+T := le_add_of_nonneg_right ht'
  obtain ⟨u,y,hy,hv⟩ := hp.optimal_exists (zero_le_one.trans ht₁) x
  obtain ⟨v,h₁,h₂⟩ := hn ht hx hy
  have h₃ := hs hx hy 1 (left_mem_Icc.mpr ht₁)
  have h₄ := hy.1.after hp.geometry zero_le_one ht'
  have h₅ : ∀ᵐ r ∂dt 0 T, ‖offset 1 u r‖ ≤ M :=
    (dt_offset 1 0 T).quasiMeasurePreserving.ae
      (ae_mono (dt_mono (by norm_num : (0:ℝ) ≤ 1+0) le_rfl) (hm hx hy))
  obtain ⟨Q,hQ⟩ := hc h₃ h₄ h₅ h₁ h₂
  refine ⟨Q,fun d hd => ?_⟩
  have he := (hy.1.restrict hp.geometry zero_le_one ht₁).join_value hp
    (mul_nonneg (le_trans (by norm_num) hd.1) ht')
  rw [← hv,hy.1.cost_split hp zero_le_one ht']
  linarith only [he,hQ d hd]

end HeatSelection
