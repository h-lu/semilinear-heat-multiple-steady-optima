module

public import HeatProof.Maximum

/-!
# The zero-reaction equation with a distributed Hilbert-space right hand side
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

def pureHeat (g : Geometry) : Problem g := ⟨1,fun _ => 0,0⟩

theorem pure_model (hg : Allowed g) : Model (pureHeat g) :=
  ⟨hg,one_pos,contDiff_const,monotone_const,rfl,MemLp.zero⟩

def Positive (x : H g) : Prop := ∀ᵐ ξ ∂dx g, 0 ≤ x ξ

theorem magnitude_pos (x : H g) : Positive (magnitude x) := by
  filter_upwards [magnitude_ae x] with ξ hx using hx.ge.trans' (abs_nonneg _)

theorem magnitude_input (hu : MemLp u 2 (dt 0 T)) :
    MemLp (magnitude ∘ u) 2 (dt 0 T) :=
  hu.of_le (magnitude_continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun _ => (magnitude_norm _).le)

theorem force_abs (hg : Allowed g) (u : Input g) :
    force hg (magnitude ∘ u) = magnitude ∘ force hg u := by
  funext t
  apply Lp.ext
  have h : ∀ᵐ ξ ∂(dx g).restrict (actuator g), magnitude (u t) ξ = |u t ξ| := by
    rw [actuator_restrict hg]
    exact magnitude_ae _
  rw [ae_restrict_iff' (actuator_measurable g)] at h
  filter_upwards [inject_ae hg (magnitude (u t)),inject_ae hg (u t),
    magnitude_ae (inject hg (u t)),h] with ξ h₁ h₂ h₃ h₄
  simp only [force,Function.comp_apply,h₁,h₃,h₂]
  by_cases hi : ξ ∈ actuator g
  · simp [hi,h₄ hi]
  simp [hi]

/-- Variation with a general H-valued source. The strong Dirichlet graph
and the temporal trace are exactly those of `Heat`. -/
structure LinearHeat (T : ℝ) (x : H g) (W y : Path g) : Prop where
  nonneg : 0 ≤ T
  forcing : MemLp W 2 (dt 0 T)
  continuous : ContinuousOn y (Icc 0 T)
  initial : y 0 = x
  strong : ∀ s : ℝ, 0 < s → s < T →
    ∃ v h : Path g, Derivatives s T y v h ∧ ∀ᵐ r ∂dt s T, v r = h r + W r

theorem linear_balance_iff :
    Balance (pureHeat g) s T y W ↔
      ∃ v h : Path g, Derivatives s T y v h ∧ ∀ᵐ r ∂dt s T, v r = h r + W r := by
  constructor
  · rintro ⟨v,h,F,hv,_,h₁⟩
    refine ⟨v,h,hv,?_⟩
    filter_upwards [h₁] with r hr
    have hF : F r = 0 :=
      Lp.ext (EventuallyEq.trans hr.1 (Lp.coeFn_zero ℝ 2 (dx g)).symm)
    rw [← hr.2,hF]
    abel
  · rintro ⟨v,h,hv,he⟩
    refine ⟨v,h,0,hv,MemLp.zero,?_⟩
    filter_upwards [he] with r hr
    exact ⟨Lp.coeFn_zero ℝ 2 (dx g),by rw [hr,Pi.zero_apply];abel⟩

theorem Heat.linear (hy : Heat (pureHeat g) T x u y) (hg : Allowed g) :
    LinearHeat T x (force hg u) y :=
  ⟨hy.1,force_mem hg hy.2.1,hy.2.2.1,hy.2.2.2.1,fun _ hs ht =>
    linear_balance_iff.mp (hy.balance hg hs ht le_rfl)⟩

theorem Heat.homogeneous (hy : Heat (pureHeat g) T x 0 y) (hg : Allowed g) :
    LinearHeat T x 0 y := by
  simpa [show force hg 0 = 0 from funext fun _ => map_zero _] using hy.linear hg

namespace LinearHeat

theorem heat {hg : Allowed g} (hy : LinearHeat T x (force hg u) y) (hu : MemLp u 2 (dt 0 T)) :
    Heat (pureHeat g) T x u y :=
  (heat_iff_balance hg).mpr ⟨hy.nonneg,hu,hy.continuous,hy.initial,
    fun _ hs ht => linear_balance_iff.mpr (hy.strong _ hs ht)⟩

theorem free (hy : LinearHeat T x 0 y) (hg : Allowed g) : Heat (pureHeat g) T x 0 y := by
  have he : force hg 0 = 0 := funext fun _ => map_zero _
  exact LinearHeat.heat (hg := hg) (by rw [he];exact hy) MemLp.zero

theorem restrict (hy : LinearHeat T x W y) (ht : 0 ≤ t) (ht' : t ≤ T) :
    LinearHeat t x W y := by
  refine ⟨ht,hy.forcing.mono_measure (dt_mono le_rfl ht'),
    hy.continuous.mono (Icc_subset_Icc le_rfl ht'),hy.initial,fun r hr hr' => ?_⟩
  obtain ⟨v,h,hd,he⟩ := hy.strong r hr (hr'.trans_le ht')
  exact ⟨v,h,hd.restrict le_rfl ht',ae_mono (dt_mono le_rfl ht') he⟩

theorem upper (hy : LinearHeat T x W y) (hg : Allowed g) (hk : 0 ≤ k)
    (hx : ∀ᵐ ξ ∂dx g, x ξ ≤ k) (hw : ∀ᵐ r ∂dt 0 T, ∀ᵐ ξ ∂dx g, W r ξ ≤ 0) :
    ∀ᵐ ξ ∂dx g, y T ξ ≤ k := by
  apply heat_upper hg hk hy.nonneg hy.continuous (by rwa [hy.initial])
  intro s hs ht
  obtain ⟨v,h,hd,he⟩ := hy.strong s hs ht
  refine ⟨v,h,hd,?_⟩
  filter_upwards [he,ae_mono (dt_mono hs.le (le_refl T)) hw] with r hr hW
  rw [hr]
  filter_upwards [hW,Lp.coeFn_add (h r) (W r)] with ξ hξ h₁ _
  rw [h₁,Pi.add_apply]
  exact add_le_of_nonpos_right hξ

theorem neg (hy : LinearHeat T x W y) : LinearHeat T (-x) (-W) (-y) := by
  refine ⟨hy.nonneg,hy.forcing.neg,hy.continuous.neg,congrArg Neg.neg hy.initial,
    fun s hs ht => ?_⟩
  obtain ⟨v,h,hd,he⟩ := hy.strong s hs ht
  refine ⟨-v,-h,hd.neg,?_⟩
  filter_upwards [he] with r hr
  simp only [Pi.neg_apply,hr,neg_add]

theorem positive (hy : LinearHeat T x W y) (hg : Allowed g) (hx : Positive x)
    (hw : ∀ᵐ r ∂dt 0 T, Positive (W r)) : ∀ t ∈ Icc 0 T, Positive (y t) := by
  intro t ht
  have h₁ : ∀ᵐ ξ ∂dx g, (-x) ξ ≤ 0 := by
    filter_upwards [hx,Lp.coeFn_neg x] with ξ hξ h
    simpa only [h,Pi.neg_apply,neg_nonpos] using hξ
  have h₂ : ∀ᵐ r ∂dt 0 t, ∀ᵐ ξ ∂dx g, (-W) r ξ ≤ 0 := by
    filter_upwards [ae_mono (dt_mono le_rfl ht.2) hw] with r hr
    filter_upwards [hr,Lp.coeFn_neg (W r)] with ξ hξ h
    simpa only [Pi.neg_apply,h,neg_nonpos] using hξ
  have h := (hy.restrict ht.1 ht.2).neg.upper hg le_rfl h₁ h₂
  filter_upwards [h,Lp.coeFn_neg (y t)] with ξ hξ he
  simpa only [Pi.neg_apply,he,neg_nonpos] using hξ

end LinearHeat
end HeatSelection
