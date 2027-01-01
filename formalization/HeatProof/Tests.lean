module

public import HeatProof.Spatial
public import Mathlib.Tactic.Linarith

/-!
# Interior test functions and weak differentiation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


section Tests

variable {φ ψ : Space g → ℝ} {O : Set (Space g)} {i : Fin g.n}

theorem partialSupport (φ : Space g → ℝ) (i : Fin g.n) :
    tsupport (partialAt i φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hf := image_eq_zero_of_notMem_tsupport
    (f := fderiv ℝ φ) (x := x) (fun h => hn (tsupport_fderiv_subset ℝ h))
  exact hx (by simp [partialAt, hf])

theorem Test.partial_isTest (hφ : Test O φ) (i : Fin g.n) :
    Test O (partialAt i φ) :=
  ⟨smooth_partial hφ.1 i,
    IsCompact.of_isClosed_subset hφ.2.1 (isClosed_tsupport _) (partialSupport φ i),
    (partialSupport φ i).trans hφ.2.2⟩

theorem Test.vanish (hφ : Test O φ) {x} (hx : x ∉ O) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport (mt (@hφ.2.2 x) hx)

theorem Test.add (hφ : Test O φ) (hψ : Test O ψ) : Test O (φ+ψ) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

theorem Test.smul (hφ : Test O φ) (c : ℝ) : Test O (c • φ) :=
  ⟨contDiff_const.smul hφ.1, hφ.2.1.comp_left (g := fun z => c • z) (smul_zero c),
    (tsupport_smul_subset_right (fun _ => c) φ).trans hφ.2.2⟩

theorem Test.mul (hφ : Test O φ) (hψ : ContDiff ℝ ∞ ψ) : Test O (φ * ψ) :=
  ⟨hφ.1.mul hψ, hφ.2.1.mul_right, tsupport_mul_subset_left.trans hφ.2.2⟩

theorem partial_add (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    partialAt i (φ+ψ) = partialAt i φ + partialAt i ψ := by
  funext x
  simp only [partialAt, fderiv_add (hφ.differentiable (by simp) x)
    (hψ.differentiable (by simp) x), add_apply, Pi.add_apply]

theorem partial_smul (hφ : ContDiff ℝ ∞ φ) (c : ℝ) :
    partialAt i (c • φ) = c • partialAt i φ := by
  funext x
  simp only [partialAt, fderiv_const_smul (hφ.differentiable (by simp) x),
    smul_apply, Pi.smul_apply]

theorem partial_mul (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    partialAt i (φ*ψ) = φ * partialAt i ψ + ψ * partialAt i φ := by
  funext x
  simp only [partialAt, fderiv_mul (hφ.differentiable (by simp) x)
    (hψ.differentiable (by simp) x), add_apply,
    smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply]

theorem field_add (hφ : Continuous φ) (hψ : Continuous ψ) :
    field (φ + ψ) (hφ.add hψ) = field φ hφ + field ψ hψ := by
  apply Lp.ext
  exact field_ae.trans (((field_ae (hf := hφ)).add (field_ae (hf := hψ))).symm.trans
    (Lp.coeFn_add _ _).symm)

theorem field_smul (hφ : Continuous φ) (c : ℝ) :
    field (c • φ) (continuous_const.smul hφ) = c • field φ hφ := by
  apply Lp.ext
  apply field_ae.trans
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  filter_upwards [field_ae (hf := hφ)] with x hx
  simp only [Pi.smul_apply,hx]

theorem field_zero (g : Geometry) : field (0 : Space g → ℝ) continuous_const = 0 :=
  Lp.ext (field_ae.trans (Lp.coeFn_zero _ _ _).symm)

theorem field_inner (hφ : Continuous φ) (a : H g) :
    ⟪field φ hφ, a⟫_ℝ = ∫ x, φ x • a x ∂dx g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [field_ae (hf := hφ)] with x hx
  rw [Real.inner_apply,hx,smul_eq_mul]

theorem field_inner_field (hφ : Continuous φ) (hψ : Continuous ψ) :
    ⟪field φ hφ, field ψ hψ⟫_ℝ = ∫ x, φ x * ψ x ∂dx g := by
  rw [field_inner]
  apply integral_congr_ae
  filter_upwards [field_ae (hf := hψ)] with x hx
  rw [hx,smul_eq_mul]

theorem Test.integral_mul (hφ : Test (domain g) φ) (ψ : Space g → ℝ) :
    (∫ x, φ x * ψ x ∂dx g) = ∫ x, φ x * ψ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [hφ.vanish hx,zero_mul]

theorem Test.integrable_mul (hφ : Test O φ) (hψ : Continuous ψ) :
    Integrable (fun x => φ x * ψ x) volume :=
  (hφ.1.continuous.mul hψ).integrable_of_hasCompactSupport hφ.2.1.mul_right

theorem Test.integrationByParts (hφ : Test (domain g) φ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin g.n) : (∫ x, φ x * partialAt i ψ x ∂dx g) =
    -(∫ x, partialAt i φ x * ψ x ∂dx g) := by
  rw [hφ.integral_mul, (hφ.partial_isTest i).integral_mul]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := φ) (g := ψ) (v := EuclideanSpace.single i (1 : ℝ))
    ((hφ.partial_isTest i).integrable_mul hψ.continuous)
    (hφ.integrable_mul (smooth_partial hψ i).continuous) (hφ.integrable_mul hψ.continuous)
    (fun x _ => hφ.1.differentiable (by simp) x) (fun x _ => hψ.differentiable (by simp) x)

end Tests

section Weak

variable {i : Fin g.n} {v w v' w' : H g}

theorem weakD_iff : WeakD i v w ↔
    ∀ (φ : Space g → ℝ) (hφ : Test (domain g) φ),
      ⟪field φ hφ.1.continuous, w⟫_ℝ =
        -⟪field (partialAt i φ) (smooth_partial hφ.1 i).continuous, v⟫_ℝ := by
  simp only [WeakD,field_inner]

theorem weakD_smooth {φ : Space g → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin g.n) :
    WeakD i (field φ hφ.continuous)
      (field (partialAt i φ) (smooth_partial hφ i).continuous) := by
  refine weakD_iff.mpr fun ψ hψ => ?_
  rw [field_inner_field,field_inner_field]
  exact hψ.integrationByParts hφ i

theorem WeakD.add (h : WeakD i v w) (h' : WeakD i v' w') : WeakD i (v+v') (w+w') := by
  refine weakD_iff.mpr fun φ hφ => ?_
  rw [inner_add_right,inner_add_right,weakD_iff.mp h φ hφ,weakD_iff.mp h' φ hφ,neg_add]

theorem WeakD.smul (h : WeakD i v w) (c : ℝ) : WeakD i (c • v) (c • w) := by
  refine weakD_iff.mpr fun φ hφ => ?_
  rw [inner_smul_right,inner_smul_right,weakD_iff.mp h φ hφ,mul_neg]

theorem WeakD.sub (h : WeakD i v w) (h' : WeakD i v' w') : WeakD i (v-v') (w-w') := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (h'.smul (-1))

theorem WeakD.zero (i : Fin g.n) : WeakD i (0 : H g) 0 := by
  simp [weakD_iff]

theorem WeakD.limit {a b : ℕ → H g} (h : ∀ k, WeakD i (a k) (b k))
    (ha : Tendsto a atTop (𝓝 v)) (hb : Tendsto b atTop (𝓝 w)) : WeakD i v w := by
  refine weakD_iff.mpr fun φ hφ => ?_
  refine tendsto_nhds_unique (tendsto_const_nhds.inner hb) ?_
  exact ((tendsto_const_nhds.inner ha).neg).congr'
    (Eventually.of_forall fun k => (weakD_iff.mp (h k) φ hφ).symm)

end Weak
end HeatSelection
