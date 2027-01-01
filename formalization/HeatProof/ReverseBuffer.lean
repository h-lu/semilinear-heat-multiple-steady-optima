module

public import HeatProof.StationaryTrace

/-!
# A spatial boundary estimate for the reversed heat response over one unit of time
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}
    {S I : Set ℝ} {Y R f j u v : Path g} {p : Mode g}


def buffer (D : Datum g) := greenMap D.hg (ones g)

theorem unit_bounded (g : Geometry) : BoundedBy (ones g) 1 := by
  filter_upwards [ones_ae (g := g)] with ξ he
  rw [he,abs_one]

theorem buffer_graph (D : Datum g) : Dirichlet D.buffer (D.buffer-ones g) :=
  green_graph D.hg _

theorem buffer_nonneg (D : Datum g) : 0 ≤ D.buffer := by
  by_cases he : ones g = 0
  · rw [buffer,he,map_zero]
  have hp : Positive (ones g) := by
    filter_upwards [ones_ae (g := g)] with ξ he using he.ge.trans' zero_le_one
  exact (Lp.coeFn_nonneg _).mp ((green_ae D.hg hp he).mono fun _ h => h.le)

theorem buffer_wall (D : Datum g) : ByWall D.buffer :=
  ⟨_,one_pos,green_wall D.hg zero_le_one (unit_bounded g)⟩

theorem buffer_cap (D : Datum g) : BoundedBy D.buffer (g.R^2) := by
  simpa only [buffer,one_mul] using (green_wall D.hg zero_le_one (unit_bounded g)).bound zero_le_one

theorem unit_moment (h : Response 1 x f u) (hc : ContinuousOn f (Icc 0 1)) :
    Response 1 0 (fun r => u r+r • f r) (fun r => r • u r) := by
  have h₁ := h.cont.add (continuousOn_id.smul hc)
  have h₂ := continuousOn_id.smul h.cont
  refine ⟨zero_le_one,dt_memLp (h₁.sub h₂) _,h₂,zero_smul _ _,?_⟩
  intro s hs ht
  obtain ⟨v,l,hv,he⟩ := h.trace s hs ht
  refine ⟨_,_,hv.mul ht.le (continuous_const (y := (1:ℝ))) hasDerivAt_id',?_⟩
  filter_upwards [he] with r hr
  rw [one_smul,hr,Pi.sub_apply,smul_add,smul_sub]
  abel

theorem unit_from_wall (D : Datum g) (h : Response 1 x f u) (hc : ContinuousOn f (Icc 0 1))
    (ha : 0 ≤ a) (hu : ∀ t ∈ Icc (0:ℝ) 1, BoundedBy (u t) a)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, BoundedBy (f t) a) :
    -(2*a) • D.buffer ≤ u 1 := by
  have hj := resting zero_le_one D.buffer_graph (-(2*a))
  have hh := hj.monotone D.hg (unit_moment h hc)
    (by rw [neg_smul];exact neg_nonpos.mpr (scale_nonneg (by positivity) D.buffer_nonneg))
  rw [one_smul] at hh
  apply hh
  intro t ht
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [hu t ht,hf t ht,Lp.coeFn_add (u t) (t • f t),Lp.coeFn_smul t (f t),
    Lp.coeFn_smul (-(2*a)) (ones g),ones_ae (g := g)] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₅,Pi.smul_apply,smul_eq_mul,h₆,h₃,Pi.add_apply,h₄,Pi.smul_apply,smul_eq_mul]
  linarith only [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 ht.1,
    mul_le_of_le_one_left ha ht.2]

end Datum
end HeatSelection.Switch
