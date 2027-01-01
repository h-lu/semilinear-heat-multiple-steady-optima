module

public import HeatProof.StripPoles

/-!
# Uniform a.e. convergence of the spatial coefficients
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


def Uniform (g : Geometry) (X : ℕ → Space g → ℝ) (x : Space g → ℝ) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ξ ∂dx g, |x ξ| ≤ C) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ᵐ ξ ∂dx g, |X n ξ-x ξ| ≤ δ

namespace Uniform
variable {X Y : ℕ → Space g → ℝ} {x y : Space g → ℝ}

theorem fixed {C : ℝ} (hc : 0 ≤ C) (hx : ∀ᵐ ξ ∂dx g, |x ξ| ≤ C) :
    Uniform g (fun _ => x) x :=
  ⟨⟨C,hc,hx⟩,fun _ hd => Eventually.of_forall fun _ => by simp [hd.le]⟩

theorem constants {a : ℕ → ℝ} {c : ℝ} (g : Geometry) (h : Tendsto a atTop (𝓝 c)) :
    Uniform g (fun n _ => a n) (fun _ => c) :=
  ⟨⟨_,abs_nonneg _,Eventually.of_forall fun _ => le_rfl⟩,fun _ hd =>
    (Metric.tendsto_nhds.mp h _ hd).mono fun _ he =>
      Eventually.of_forall fun _ => by rw [Real.dist_eq] at he; exact he.le⟩

theorem congr (h : Uniform g X x)
    (he : ∀ n, Y n =ᵐ[dx g] X n) (hf : y =ᵐ[dx g] x) : Uniform g Y y := by
  obtain ⟨⟨C,hc,hb⟩,h⟩ := h
  refine ⟨⟨C,hc,?_⟩,fun δ hd => ?_⟩
  · filter_upwards [hf,hb] with ξ e h using by rwa [e]
  filter_upwards [h δ hd] with n hn
  filter_upwards [he n,hf,hn] with ξ e f h using by rwa [e,f]

theorem neg (h : Uniform g X x) : Uniform g (fun n ξ => -(X n ξ)) (fun ξ => -x ξ) := by
  obtain ⟨⟨C,hc,hb⟩,h⟩ := h
  refine ⟨⟨C,hc,by simpa using hb⟩,fun δ hd => ?_⟩
  filter_upwards [h δ hd] with n hn
  filter_upwards [hn] with ξ he using by rwa [neg_sub_neg,abs_sub_comm]

theorem add (h : Uniform g X x) (k : Uniform g Y y) :
    Uniform g (fun n ξ => X n ξ+Y n ξ) (fun ξ => x ξ+y ξ) := by
  obtain ⟨⟨C,hc,hb⟩,h⟩ := h
  obtain ⟨⟨D,hd,he⟩,k⟩ := k
  refine ⟨⟨C+D,add_nonneg hc hd,?_⟩,fun δ hp => ?_⟩
  · filter_upwards [hb,he] with ξ ha hh using (abs_add_le _ _).trans (add_le_add ha hh)
  filter_upwards [h _ (half_pos hp),k _ (half_pos hp)] with n hn hm
  filter_upwards [hn,hm] with ξ ha hh
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add ha hh).trans_eq (add_halves _))

theorem sub (h : Uniform g X x) (k : Uniform g Y y) :
    Uniform g (fun n ξ => X n ξ-Y n ξ) (fun ξ => x ξ-y ξ) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Uniform g X x) (k : Uniform g Y y) :
    Uniform g (fun n ξ => X n ξ*Y n ξ) (fun ξ => x ξ*y ξ) := by
  obtain ⟨⟨C,hc,hb⟩,h⟩ := h
  obtain ⟨⟨D,hd,he⟩,k⟩ := k
  refine ⟨⟨C*D,mul_nonneg hc hd,?_⟩,fun δ hp => ?_⟩
  · filter_upwards [hb,he] with ξ ha hh
    rw [abs_mul]; exact mul_le_mul ha hh (abs_nonneg _) hc
  let η := δ/(1+C+D)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [h _ hη,k _ hη,h _ one_pos] with n hn hm hl
  filter_upwards [hb,he,hn,hm,hl] with ξ hx hy ha hh h'
  have hu := (abs_sub_abs_le_abs_sub (X n ξ) (x ξ)).trans h'
  rw [show X n ξ*Y n ξ-x ξ*y ξ =
    X n ξ*(Y n ξ-y ξ)+(X n ξ-x ξ)*y ξ by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have ht : |X n ξ| ≤ 1+C := by linarith only [hu,hx]
  apply (add_le_add (mul_le_mul ht hh (abs_nonneg _) (by positivity))
    (mul_le_mul ha hy (abs_nonneg _) hη.le)).trans_eq
  unfold η
  field_simp

end Uniform
end HeatSelection.Switch
