module

public import HeatProof.Duality

/-!
# L¹ contraction and a short-time L² estimate for nonnegative initial states
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

theorem Positive.zero (g : Geometry) : Positive (0:H g) := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ hξ using hξ.ge

theorem Positive.inner_ones (hx : Positive x) : ⟪x,ones g⟫_ℝ = mass x := by
  rw [mass_eq,real_inner_comm]
  have he : magnitude x = x := by
    apply Lp.ext
    filter_upwards [magnitude_ae x,hx] with ξ h1 h2 using h1.trans (abs_of_nonneg h2)
  rw [he]

theorem Positive.inner_upper (hx : Positive x) (hc : ∀ᵐ ξ ∂dx g, c ξ ≤ k) :
    ⟪x,c⟫_ℝ ≤ k*mass x := by
  rw [L2.inner_def,mass,← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner _ _)
    (((Lp.memLp x).integrable (by norm_num)).abs.const_mul _)
  filter_upwards [hx,hc] with ξ hx' hc'
  rw [Real.inner_apply,abs_of_nonneg hx',mul_comm k]
  exact mul_le_mul_of_nonneg_left hc' hx'

theorem free_exists (hg : Allowed g) (ht : 0 ≤ T) (x : H g) :
    ∃ y, LinearHeat T x 0 y := by
  obtain ⟨y,hy,_⟩ := (pure_model hg).heat_exists ht x (u := 0) MemLp.zero
  exact ⟨y,hy.homogeneous hg⟩

namespace LinearHeat

theorem positive_free (hy : LinearHeat T x 0 y) (hg : Allowed g) (hx : Positive x)
    (ht : t ∈ Icc 0 T) : Positive (y t) :=
  hy.positive hg hx (Eventually.of_forall fun _ => Positive.zero _) _ ht

theorem free_upper (hy : LinearHeat T x 0 y) (hg : Allowed g) (hk : 0 ≤ k)
    (hx : ∀ᵐ ξ ∂dx g, x ξ ≤ k) : ∀ᵐ ξ ∂dx g, y T ξ ≤ k := by
  apply hy.upper hg hk hx
  exact Eventually.of_forall fun _ => (Lp.coeFn_zero ℝ 2 (dx g)).mono fun _ h => h.le

theorem mass_le (hy : LinearHeat T x 0 y) (hg : Allowed g) (hx : Positive x)
    (ht : t ∈ Icc 0 T) : mass (y t) ≤ mass x := by
  obtain ⟨z,hz⟩ := free_exists hg ht.1 (ones g)
  rw [← (hy.positive_free hg hx ht).inner_ones,(hy.restrict ht.1 ht.2).symmetric hz]
  simpa only [one_mul] using hx.inner_upper (hz.free_upper hg zero_le_one (ones_ae.mono fun _ h => h.le))

theorem norm_anti (hy : LinearHeat T x 0 y) (hg : Allowed g) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) : ‖y b‖ ≤ ‖y a‖ := by
  have h : Heat (pureHeat g) (b-a) (y a) (fun _ => 0) (offset a y) :=
    (hy.free hg).part hg ha hab hb
  have hi := h.nonexpansive ((Steady.zero (pure_model hg)).heat hg h.1)
    (pure_model hg) (right_mem_Icc.mpr h.1)
  simpa only [offset_end,dist_zero_right] using hi

theorem half_decay (hy : LinearHeat T x 0 y) (hg : Allowed g) (hx : Positive x)
    (ht : 0 < T) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    T * ‖y T‖ ^ 2 ≤ T * (2 * mass x ^ 2 / (δ^3 * unitVolume g)) +
      3*δ^2 * ‖y (T/2)‖ ^ 2 := by
  let M := 2 * mass x ^ 2 / (δ^3 * unitVolume g)
  let B := 2*(M - ‖y T‖^2)/(3*δ^2)
  have hs := half_pos ht
  have hst := half_lt_self ht
  obtain ⟨v,h,hv,he⟩ := hy.strong (T/2) hs hst
  have h₁ : ∀ᵐ r ∂dt (T/2) T, 2*⟪y r,v r⟫_ℝ ≤ B := by
    filter_upwards [dt_ae_closed (T/2) T,hv.2.2.2,he] with r hr hd' he'
    have hr' := hs.le.trans hr.1
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hy.norm_anti hg hr' hr.2 le_rfl) 2
    have h₃ : 2*mass (y r)^2 / (δ^3 * unitVolume g) ≤ M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mass_nonneg _) (hy.mass_le hg hx ⟨hr',hr.2⟩) 2) zero_le_two)
        (mul_pos (by positivity) (unitVolume_pos g)).le
    rw [he',Pi.zero_apply,add_zero]
    apply (le_div_iff₀ (by positivity : 0 < 3*δ^2)).mpr
    linarith only [h₂,h₃,hd'.nash hg hδ hd]
  have hi := hv.primitive.energy_bound hst.le (integrable_const B) h₁
  rw [integral_const,dt_univ hst.le,smul_eq_mul] at hi
  unfold B at hi
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 3*δ^2)] at hi
  change T*‖y T‖^2 ≤ T*M + _
  linarith only [hi,mul_nonneg (show 0 ≤ 3*δ^2 by positivity) (sq_nonneg ‖y T‖)]

end LinearHeat
end HeatSelection
