module

public import HeatProof.GraphMultiplier

/-!
# Passage from smooth zero boundary functions to the full Dirichlet graph
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace Carleman

variable {φ ψ w f d a b k : Space g → ℝ} {α τ : ℝ} {x : Space g} {i : Fin g.n}

theorem lapOp_field (hg : Allowed g) (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    (hd : Dirichlet (field w hw.continuous) (field (lap w) (lap_smooth hw).continuous)) :
    lapOp hg hf (field (lap w) (lap_smooth hw).continuous) =
      field (lap (f*w)) (lap_smooth (w := f*w) (hf.mul hw)).continuous := by
  rw [lapOp,add_apply,add_apply,ContinuousLinearMap.comp_apply,
    neg_apply,← map_neg,hd.inverse hg,smul_apply,cross_field hg hf hw hd,
    times_field,times_field,← field_smul,← field_add,← field_add]
  congr 1
  ext x
  rw [lap_mul hf hw]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem dirichlet_induction (hg : Allowed g) {Q : H g → H g → Prop}
    (hs : ∀ (φ : Space g → ℝ) (h : ContDiff ℝ ∞ φ),
      Q (field (wall g * φ) ((wall_smooth g).mul h).continuous)
        (field (lap (wall g * φ)) (lap_smooth (w := wall g * φ)
          ((wall_smooth g).mul h)).continuous))
    (hl : ∀ ⦃Y Z : ℕ → H g⦄ ⦃y z : H g⦄, (∀ n, Q (Y n) (Z n)) →
      Tendsto Y atTop (𝓝 y) → Tendsto Z atTop (𝓝 z) → Q y z)
    {y z : H g} (hd : Dirichlet y z) : Q y z := by
  obtain ⟨F,hF,hz⟩ := mem_closure_iff_seq_limit.mp (lap_dense hg z)
  have hy : Tendsto (fun n => poisson hg (-(F n))) atTop (𝓝 y) := by
    rw [← hd.inverse hg]
    exact ((poisson hg).continuous.tendsto _).comp hz.neg
  refine hl (fun n => ?_) hy hz
  obtain ⟨φ,hφ,he⟩ := hF n
  rw [← he,(wall_dirichlet hg hφ).inverse hg]
  exact hs φ hφ

theorem weighted_graph (hg : Allowed g) (hf : ContDiff ℝ ∞ f)
    {y z : H g} (hd : Dirichlet y z) :
    Dirichlet (times hf.continuous y) (lapOp hg hf z) := by
  refine dirichlet_induction (Q := fun y z => Dirichlet (times hf.continuous y)
    (lapOp hg hf z)) hg ?_ ?_ hd
  · intro φ hφ
    have hw : ContDiff ℝ ∞ (wall g * φ) := (wall_smooth g).mul hφ
    rw [times_field,lapOp_field hg hf hw (wall_dirichlet hg hφ)]
    have he : f*(wall g * φ) = wall g*(f*φ) := mul_left_comm _ _ _
    convert wall_dirichlet hg (φ := f*φ) (hf.mul hφ) using 1 <;> congr 1
    exact congrArg lap he
  intro Y Z y z h hy hz
  exact Dirichlet.limit hg h (((times hf.continuous).continuous.tendsto _).comp hy)
    (((lapOp hg hf).continuous.tendsto _).comp hz)

theorem weighted_time (hg : Allowed g) (hf : ContDiff ℝ ∞ f)
    {s T : ℝ} {y v h : Path g} (hd : Derivatives s T y v h) :
    Derivatives s T (fun t => times hf.continuous (y t)) (fun t => times hf.continuous (v t))
      (fun t => lapOp hg hf (h t)) :=
  ⟨(times hf.continuous).comp_memLp' hd.1,(lapOp hg hf).comp_memLp' hd.2.1,
    (hd.primitive.map _).2,hd.2.2.2.mono fun _ h => weighted_graph hg hf h⟩

end Carleman
end HeatSelection
