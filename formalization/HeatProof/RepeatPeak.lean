module

public import HeatProof.LinearMotion

/-!
# A repeated state segment excludes an early weighted maximum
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

variable {τ A : ℝ}

/-- Both equations in the interior, with continuous traces up to the two ends. -/
structure InteriorMotion (hg : Allowed g) (D : Linearized P a b) (T : ℝ)
    (x p : Path g) : Prop where
  state : ContinuousOn x (Icc 0 T)
  costate : ContinuousOn p (Icc 0 T)
  strong : ∀ ⦃s t : ℝ⦄, 0 < s → s < t → t < T → LinearMotion hg D s t x p

theorem InteriorMotion.repeat_pair (hm : InteriorMotion hg D T x p) (hp : Model P)
    (ha : BoundedBy a R) (hτ : 0 < τ) (hA : τ ≤ A) (ht : τ+A < T)
    (h : EqOn (offset τ x) x (Icc 0 τ)) :
    EqOn (offset τ x) x (Icc 0 A) ∧ EqOn (offset τ p) p (Icc 0 A) := by
  have ht' := (lt_add_of_pos_left A hτ).trans ht
  have h₀ := hτ.trans_le hA
  have he (t) (hr : t ∈ Ioo 0 A) :
      offset τ x t = x t ∧ offset τ p t = p t := by
    obtain ⟨s,hs,h₁⟩ := exists_between (lt_min hr.1 hτ)
    obtain ⟨hr',hs'⟩ := lt_min_iff.mp h₁
    have h₁ := hs'.trans_le hA
    have hj := (hm.strong (add_pos hτ hs) (add_lt_add_right h₁ τ) ht).translate.sub
      (hm.strong hs h₁ ht')
    have hz : EqOn (offset τ x-x) 0 (Icc s τ) :=
      fun r h' => sub_eq_zero.mpr (h (Icc_subset_Icc hs.le le_rfl h'))
    have hq := (hj.restrict le_rfl hA).vanish hp ha hs' hz
    have hh := hj.initial h₁ (hz (left_mem_Icc.mpr hs'.le)) (hq (left_mem_Icc.mpr hs'.le))
      t ⟨hr'.le,hr.2.le⟩
    exact ⟨sub_eq_zero.mp hh.1,sub_eq_zero.mp hh.2⟩
  have hd (y : Path g) (hc : ContinuousOn y (Icc 0 T))
      (hh : EqOn (offset τ y) y (Ioo 0 A)) :
      EqOn (offset τ y) y (Icc 0 A) := by
    have h₁ : ContinuousOn (offset τ y) (Icc 0 A) :=
      hc.comp (continuousOn_const.add continuousOn_id)
        (fun r hr => ⟨add_nonneg hτ.le hr.1,(add_le_add_right hr.2 τ).trans ht.le⟩)
    have h₂ := hc.mono (Icc_subset_Icc le_rfl ht'.le)
    rw [← closure_Ioo h₀.ne] at h₁ h₂ ⊢
    exact hh.of_subset_closure h₁ h₂ subset_closure Subset.rfl
  exact ⟨hd x hm.state (fun _ h' => (he _ h').1),hd p hm.costate (fun _ h' => (he _ h').2)⟩

theorem InteriorMotion.no_peak (hm : InteriorMotion hg D T x p) (hp : Model P)
    (ha : BoundedBy a R) (hα : 0 < α) (hτ : 0 < τ) (hA : τ ≤ A) (ht : τ+A < T)
    (h : EqOn (offset τ x) x (Icc 0 τ))
    (hb : ∀ r ∈ Icc 0 T, expPair α r (x r) (p r) ≤ 1)
    (hr : t ∈ Icc 0 A) : expPair α t (x t) (p t) ≠ 1 := by
  intro he
  obtain ⟨hy,hz⟩ := hm.repeat_pair hp ha hτ hA ht h
  have hi := hb (τ+t) ⟨add_nonneg hτ.le hr.1,(add_le_add_right hr.2 τ).trans ht.le⟩
  change expPair α (τ+t) (offset τ x t) (offset τ p t) ≤ 1 at hi
  rw [hy hr,hz hr,expPair,mul_add,Real.exp_add,mul_pow,mul_assoc] at hi
  rw [expPair] at he
  rw [he,mul_one] at hi
  exact (one_lt_pow₀ (Real.one_lt_exp_iff.mpr (mul_pos hα hτ)) (by decide : (2:ℕ) ≠ 0)).not_ge hi

end HeatSelection
