module

public import HeatProof.ShiftDefect

/-!
# Absorbing small errors with a screened Dirichlet barrier and a homogeneous solution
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


def extra (g : Geometry) (e : ℝ) := e*(1+g.R^2)

theorem buffer_order (D : Datum g) (he : 0 ≤ s) :
    s • ones g + inside D.hg (s • D.buffer) ≤ extra g s • ones g := by
  rw [map_smul,extra,mul_smul,← smul_add]
  apply ordered_smul he
  rw [add_smul,one_smul]
  apply add_le_add le_rfl
  apply unit_upper
  filter_upwards [inside_ae D.hg D.buffer,D.buffer_cap] with ξ hi hb
  rw [hi]
  by_cases hξ : ξ ∈ actuator g
  · rwa [indicator_of_mem hξ,one_mul]
  rw [indicator_of_notMem hξ,zero_mul,abs_zero]
  exact sq_nonneg _

theorem mode_motion (p : Mode g) (a d : ℝ) : Forward S (run (-p.rate) d a p.φ) 0 := by
  have hh : Dirichlet p.φ (p.φ+(-p.rate) • p.φ-(0:H g)) := by
    rw [neg_smul,← sub_eq_add_neg,sub_zero]
    exact p.graph
  have hj := profile_forward (S := S) hh d a
  simpa only [show run (-p.rate) d a (0:H g) = 0 from funext fun _ => smul_zero _] using hj

theorem mode_nn (hg : Allowed g) (p : Mode g) : 0 ≤ p.φ := (mode_floor p).nonneg hg

theorem buffer_small (D : Datum g) (p : Mode g) (a b : ℝ) (hd : 0 < d) :
    ∃ e : ℝ, 0 < e ∧ ∀ t ∈ Icc a b, extra g e • D.buffer ≤ run (-p.rate) d a p.φ t := by
  obtain ⟨m,hm,hh⟩ := (AboveWall.smul (mode_floor p)
    (pulse_pos (-p.rate) a b hd)).covers D.buffer_wall
  have hp : 0 < 1+g.R^2 := by positivity
  refine ⟨_,div_pos hm hp,fun t ht => ?_⟩
  rw [extra,div_mul_cancel₀ _ hp.ne']
  apply hh.trans
  apply scale_mono (mode_nn D.hg p)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (sub_le_sub_right ht.2 _) (neg_nonpos.mpr p.pos.le))) hd.le

def supplement (D : Datum g) (p : Mode g) (a d e : ℝ) : Path g :=
  (fun _ => extra g e • D.buffer) - run (-p.rate) (2*d) a p.φ

theorem supplement_le (D : Datum g) (p : Mode g) (hd : 0 < d)
    (hh : extra g s • D.buffer ≤ run (-p.rate) d a p.φ t) :
    D.supplement p a d s t ≤ -run (-p.rate) d a p.φ t ∧
    D.supplement p a d s t ≤ 0 := by
  have hv : run (-p.rate) (2*d) a p.φ t = run (-p.rate) d a p.φ t+run (-p.rate) d a p.φ t := by
    simp only [run,pulse,two_mul,add_mul,add_smul]
  have hr : 0 ≤ run (-p.rate) d a p.φ t :=
    scale_nonneg (pulse_pos _ _ _ hd).le (mode_nn D.hg p)
  have hu : D.supplement p a d s t ≤ -run (-p.rate) d a p.φ t := by
    rw [supplement,Pi.sub_apply,hv,← sub_sub]
    exact (sub_le_sub_right (sub_nonpos.mpr hh) _).trans_eq (zero_sub _)
  exact ⟨hu,hu.trans (neg_nonpos.mpr hr)⟩

end Datum
end HeatSelection.Switch
