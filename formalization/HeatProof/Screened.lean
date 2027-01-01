module

public import HeatProof.StrongPositive

/-!
# The screened Dirichlet inverse on the given state space
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


variable {x y f h : H g}

theorem solveD (hg : Allowed g) (f : H g) : ∃! x, Dirichlet x (x-f) := by
  obtain ⟨x,hx⟩ := shift_solve hg zero_le_one f
  refine ⟨x,by simpa only [one_smul] using hx,?_⟩
  intro y hy
  have hd := hx.shift_difference (b := y) (h := f) (by rwa [one_smul]) hg
  rw [sub_self,norm_zero] at hd
  have hle := nonpos_of_mul_nonpos_right hd (add_pos (gap_pos hg) zero_lt_one)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

theorem D_le (hg : Allowed g) (hx : Dirichlet x (x-f)) : ‖x‖ ≤ ‖f‖ := by
  have hd := (show Dirichlet x ((1:ℝ) • x - f) by rwa [one_smul]).shift_bound hg
  linarith only [hd,mul_nonneg (gap_pos hg).le (norm_nonneg x)]

def greenMap (hg : Allowed g) : H g →L[ℝ] H g :=
  LinearMap.mkContinuous
    { toFun := fun f => (solveD hg f).choose
      map_add' := by
        intro f h
        apply (solveD hg _).unique (solveD hg (f+h)).choose_spec.1
        simpa only [add_sub_add_comm] using
          ((solveD hg f).choose_spec.1.add (solveD hg h).choose_spec.1)
      map_smul' := by
        intro c f
        apply (solveD hg _).unique (solveD hg (c • f)).choose_spec.1
        simpa only [RingHom.id_apply,smul_sub] using ((solveD hg f).choose_spec.1.smul c) }
    1 (fun f => by rw [one_mul]; exact D_le hg (solveD hg f).choose_spec.1)

theorem green_graph (hg : Allowed g) (f : H g) :
    Dirichlet (greenMap hg f) (greenMap hg f-f) := (solveD hg f).choose_spec.1

theorem green_iff (hg : Allowed g) : greenMap hg f = x ↔ Dirichlet x (x-f) :=
  ⟨fun e => e ▸ green_graph hg f,
    fun hx => (solveD hg f).unique (green_graph hg f) hx⟩

theorem green_inj (hg : Allowed g) : Function.Injective (greenMap hg) := by
  intro f h he
  exact sub_right_inj.mp
    ((green_graph hg f).unique ((green_iff hg).mp he.symm))

theorem green_self (hg : Allowed g) (f h : H g) :
    ⟪greenMap hg f,h⟫_ℝ = ⟪f,greenMap hg h⟫_ℝ := by
  have e := (green_graph hg f).symm_inner (green_graph hg h)
  rw [inner_sub_left,inner_sub_right] at e
  exact sub_right_inj.mp e

theorem green_norm (hg : Allowed g) (f : H g) : ‖greenMap hg f‖ ≤ ‖f‖ :=
  D_le hg (green_graph hg f)

theorem green_bound (hg : Allowed g) (f : H g) :
    BoundedBy (greenMap hg f) (21*nashFactor g*‖f‖) := by
  refine (graph_uniform hg (green_graph hg f)).mono ?_
  rw [mul_assoc,mul_left_comm]
  have hp := nashFactor_pos g
  nlinarith only [mul_le_mul_of_nonneg_left (green_norm hg f) hp.le,
    mul_le_mul_of_nonneg_left (norm_sub_le (greenMap hg f) f) hp.le]

theorem green_pos (hg : Allowed g) (hf : Positive f) (hn : f ≠ 0) {Y : Space g → ℝ}
    (hY : Values (greenMap hg f) Y) : ∀ ξ ∈ domain g, 0 < Y ξ := by
  apply strong_pos hg (green_graph hg f) one_pos _ (fun h => hn
    (green_inj hg (h.trans (map_zero _).symm))) hY
  filter_upwards [hf,Lp.coeFn_sub (greenMap hg f) f] with ξ hx hs
  rw [hs,Pi.sub_apply,one_mul]
  exact sub_le_self _ hx

end HeatSelection.Switch
