module

public import HeatProof.KernelBound

/-!
# Bounds in spatial essential supremum from time-uniform H forcing
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

theorem upper_of_pairing (hk : 0 ≤ k) (h : ∀ q : H g, Positive q → ⟪x,q⟫_ℝ ≤ k * mass q) :
    ∀ᵐ ξ ∂dx g, x ξ ≤ k := by
  let q := Barrier.test hk x
  have he : ∀ᵐ ξ ∂dx g, q ξ = Real.smoothTransition (x ξ-k) := Barrier.test_ae hk x
  have hq : Positive q := he.mono fun _ h' => h'.ge.trans' (Real.smoothTransition.nonneg _)
  let f (ξ : Space g) := ⟪x ξ,q ξ⟫_ℝ - k * |q ξ|
  have h₁ : Integrable (fun ξ => k * |q ξ|) (dx g) :=
    ((Lp.memLp q).integrable (by norm_num)).abs.const_mul _
  have hf : Integrable f (dx g) := (L2.integrable_inner x q).sub h₁
  have heq : ∀ᵐ ξ ∂dx g, f ξ = q ξ * (x ξ - k) := by
    filter_upwards [hq] with ξ hξ
    unfold f
    rw [Real.inner_apply,abs_of_nonneg hξ]
    ring
  have h₀ : 0 ≤ᵐ[dx g] f := by
    filter_upwards [he,heq,hq] with ξ hξ hξ' hξ''
    rw [Pi.zero_apply,hξ']
    rcases le_total (x ξ) k with h'|h'
    · rw [hξ,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h'),zero_mul]
    exact mul_nonneg hξ'' (sub_nonneg.mpr h')
  have hi : (∫ ξ, f ξ ∂dx g) ≤ 0 := by
    unfold f
    rw [integral_sub (L2.integrable_inner _ _) h₁,integral_const_mul,sub_nonpos,← L2.inner_def]
    exact h q hq
  have hj := (integral_eq_zero_iff_of_nonneg_ae h₀ hf).mp
    (hi.antisymm (integral_nonneg_of_ae h₀))
  filter_upwards [he,heq,hj] with ξ hξ hξ' hξ''
  by_contra! hl
  have hh := mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.mpr hl)) (sub_pos.mpr hl)
  rw [hξ',hξ,Pi.zero_apply] at hξ''
  exact hh.ne' hξ''

theorem fourth_one : fourth 1 = 1 := by simp [fourth]

theorem fourth_le_one (ht : T ≤ 1) : fourth T ≤ 1 :=
  (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ht)).trans fourth_one.le

variable {M R : ℝ}

def smoothSize (g : Geometry) (R M : ℝ) := nashFactor g * (R + 10*M)

theorem LinearHeat.unit_upper (hy : LinearHeat 1 x W y) (hg : Allowed g)
    (hx : ‖x‖ ≤ R) (hm : ∀ᵐ r ∂dt 0 1, ‖W r‖ ≤ M) (hM : 0 ≤ M) :
    ∀ᵐ ξ ∂dx g, y 1 ξ ≤ smoothSize g R M := by
  have hR := (norm_nonneg _).trans hx
  apply upper_of_pairing (mul_nonneg (nashFactor_pos g).le (by positivity))
  intro q hq
  obtain ⟨z,hz⟩ := free_exists hg zero_le_one q
  have h := hy.force_pair hz hg hq le_rfl hm hM
  have h₁ := hz.smoothing hg hq le_rfl
  rw [one_mul,fourth_one,mul_one] at h₁
  have h₂ := ((le_abs_self _).trans (abs_real_inner_le_norm x (z 1))).trans
    (mul_le_mul hx h₁ (norm_nonneg _) hR)
  rw [fourth_one] at h
  linarith only [h,h₂]

theorem LinearHeat.short_upper (hy : LinearHeat T x W y) (hg : Allowed g)
    (ht : T ≤ 1) (hR : 0 ≤ R) (hx : ∀ᵐ ξ ∂dx g, x ξ ≤ R)
    (hm : ∀ᵐ r ∂dt 0 T, ‖W r‖ ≤ M) (hM : 0 ≤ M) :
    ∀ᵐ ξ ∂dx g, y T ξ ≤ R + 10*M*nashFactor g := by
  have hn := nashFactor_pos g
  apply upper_of_pairing (by positivity)
  intro q hq
  obtain ⟨z,hz⟩ := free_exists hg hy.nonneg q
  have h := hy.force_pair hz hg hq ht hm hM
  have ht' := right_mem_Icc.mpr hy.nonneg
  have h₁ := ((hz.positive_free hg hq ht').inner_upper hx).trans
    (mul_le_mul_of_nonneg_left (hz.mass_le hg hq ht') hR)
  rw [real_inner_comm] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (fourth_le_one ht)
    (show 0 ≤ 10*M*nashFactor g*mass q from mul_nonneg (by positivity) (mass_nonneg _))
  linarith only [h,h₁,h₂]

theorem Heat.unit_bound (hy : Heat P 1 x u y) (hp : Model P)
    (hx : ‖x‖ ≤ R) (hm : ∀ᵐ r ∂dt 0 1, ‖u r‖ ≤ M) (hM : 0 ≤ M) :
    BoundedBy (y 1) (smoothSize g R M) := by
  obtain ⟨z,hz,_⟩ := (pure_model hp.geometry).heat_exists hy.1 (magnitude x)
    (magnitude_input hy.2.1)
  have h := (hz.linear hp.geometry).unit_upper hp.geometry
    ((magnitude_norm x).le.trans hx) (by simpa only [force,LinearIsometry.norm_map,
      Function.comp_apply,magnitude_norm]) hM
  exact (hy.dominated hp hz).and h |>.mono fun _ h' => h'.1.trans h'.2

theorem Heat.short_bound (hy : Heat P T x u y) (hp : Model P)
    (ht : T ≤ 1) (hR : 0 ≤ R) (hx : BoundedBy x R)
    (hm : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) (hM : 0 ≤ M) :
    BoundedBy (y T) (R+10*M*nashFactor g) := by
  obtain ⟨z,hz,_⟩ := (pure_model hp.geometry).heat_exists hy.1 (magnitude x)
    (magnitude_input hy.2.1)
  have h := (hz.linear hp.geometry).short_upper hp.geometry ht hR
    ((magnitude_ae x).and hx |>.mono fun _ h' => h'.1.le.trans h'.2)
    (by simpa only [force,LinearIsometry.norm_map,Function.comp_apply,magnitude_norm]) hM
  exact (hy.dominated hp hz).and h |>.mono fun _ h' => h'.1.trans h'.2

end HeatSelection
