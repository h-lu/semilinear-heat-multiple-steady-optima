module

public import HeatProof.PeakLocation

/-!
# The two real linearized equations on finite intervals
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ α : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L ε δ : ℝ}

variable {y z : Path g}

def linForward (hg : Allowed g) (D : Linearized P a b) (x p : H g) :=
  -D.Q x - feedbackMap hg p

def linBackward (D : Linearized P a b) (x p : H g) := -D.Q p + D.M x

def LinearMotion (hg : Allowed g) (D : Linearized P a b) (s T : ℝ) (x p : Path g) :=
  ∃ v q h l : Path g, Derivatives s T x v h ∧ Derivatives s T p q l ∧
    ∀ᵐ r ∂dt s T, v r-h r = linForward hg D (x r) (p r) ∧
      -q r-l r = linBackward D (x r) (p r)

theorem residual_eq (hg : Allowed g) (D : Linearized P a b) (x p v q h l : H g) :
    forwardR hg D 0 x p v h = v-h-linForward hg D x p ∧
    backwardR D 0 x p q l = -q-l-linBackward D x p := by
  simp only [forwardR,backwardR,linForward,linBackward,neg_zero,zero_smul]
  constructor <;> abel

theorem LinearMotion.restrict (hm : LinearMotion hg D s T x p) {r : ℝ} (ha : s ≤ r)
    (hb : t ≤ T) : LinearMotion hg D r t x p := by
  obtain ⟨v,q,h,l,hx,hp,he⟩ := hm
  exact ⟨_,_,_,_,hx.restrict ha hb,hp.restrict ha hb,ae_mono (dt_mono ha hb) he⟩

theorem LinearMotion.translate {d : ℝ} (hm : LinearMotion hg D (d+s) (d+T) x p) :
    LinearMotion hg D s T (offset d x) (offset d p) := by
  obtain ⟨v,q,h,l,hx,hp,he⟩ := hm
  exact ⟨_,_,_,_,hx.translate,hp.translate,(dt_offset d s T).quasiMeasurePreserving.ae he⟩

theorem LinearMotion.sub (hm : LinearMotion hg D s T x p)
    (hn : LinearMotion hg D s T y z) : LinearMotion hg D s T (x-y) (p-z) := by
  obtain ⟨v,q,h,l,hx,hp,he⟩ := hm
  obtain ⟨v',q',h',l',hy,hz,he'⟩ := hn
  refine ⟨_,_,_,_,hx.sub hy,hp.sub hz,?_⟩
  filter_upwards [he,he'] with r hr hr'
  have h₁ := congrArg₂ (· - ·) hr.1 hr'.1
  have h₂ := congrArg₂ (· - ·) hr.2 hr'.2
  simp only [Pi.sub_apply,linForward,linBackward,map_sub] at *
  constructor
  · convert h₁ using 1 <;> abel
  · convert h₂ using 1 <;> abel

theorem LinearMotion.initial (hm : LinearMotion hg D s T x p)
    (ht : s < T) (h₁ : x s = 0) (h₂ : p s = 0) :
    ∀ r ∈ Icc s T, x r = 0 ∧ p r = 0 := by
  obtain ⟨v,q,h,l,hx,hp,he⟩ := hm
  have hh : smallResidual hg D 0 0 s T x p v q h l := by
    filter_upwards [he] with r hr
    rw [(residual_eq hg D (x r) (p r) (v r) (q r) (h r) (l r)).1,(residual_eq hg D (x r) (p r) (v r) (q r) (h r) (l r)).2,hr.1,hr.2]
    simp [pairSq]
  exact hh.forces.initial hg hx hp ht h₁ h₂

theorem Derivatives.vanish (hx : Derivatives s T x v h) (ht : s ≤ T)
    (hz : EqOn x 0 (Icc s T)) : ∀ᵐ r ∂dt s T, v r = 0 ∧ h r = 0 := by
  filter_upwards [hx.primitive.hasDeriv ht,hx.2.2.2,dt_ae s T] with r hv hh hr
  have he : x =ᶠ[𝓝 r] 0 := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using hz (Ioo_subset_Icc_self ht)
  rw [hz (Ioo_subset_Icc_self hr),Pi.zero_apply] at hh
  exact ⟨hv.unique ((hasDerivAt_const r (0 : H g)).congr_of_eventuallyEq he),
    hh.unique (Dirichlet.zero g)⟩

theorem LinearMotion.vanish (hm : LinearMotion hg D s T x p)
    (hp : Model P) (ha : BoundedBy a R)
    (ht : s < T) (hz : EqOn x 0 (Icc s T)) : EqOn p 0 (Icc s T) := by
  obtain ⟨v,q,h,l,hx,hp',he⟩ := hm
  obtain ⟨K,Q,hQ⟩ := hp.coefficient R
  apply Carleman.backward_zero (L := K) hg hp' ht
  · filter_upwards [hx.vanish ht.le hz,he,dt_ae_closed s T] with r hr hh hr'
    have h₁ := hh.1
    simp only [hr.1,hr.2,sub_zero,linForward,hz hr',Pi.zero_apply,map_zero,neg_zero,
      zero_sub,eq_neg_iff_add_eq_zero,zero_add,feedbackMap_apply] at h₁
    exact (inject hg).injective (h₁.trans (map_zero _).symm)
  filter_upwards [he,dt_ae_closed s T] with r hr hr'
  rw [hr.2,linBackward,hz hr',Pi.zero_apply,map_zero,add_zero]
  filter_upwards [Lp.coeFn_neg (D.Q (p r)),D.potential (p r),ha] with ξ h₁ h₂ h₃
  rw [h₁,Pi.neg_apply,abs_neg,h₂,abs_mul,← hQ _ h₃,abs_of_nonneg (Q.bounds _).1]
  exact mul_le_mul_of_nonneg_right (Q.bounds _).2 (abs_nonneg _)

end HeatSelection
