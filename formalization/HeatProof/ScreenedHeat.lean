module

public import HeatProof.HeatGroundState

/-!
Forward responses with the unit zeroth order term kept on the left
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace PrincipalHeat
variable {hg : Allowed g} {x y z : H g} {r t s T k : ℝ} {u v f : Path g}


def Response (T : ℝ) (x : H g) (f u : Path g) : Prop := LinearHeat T x (f-u) u

theorem homogeneous (hg : Allowed g) (ht : 0 ≤ T) (x : H g) :
    ∃ u, Response T x 0 u := by
  let P : Problem g := ⟨1,id,0⟩
  have hp : Model P := ⟨hg,one_pos,contDiff_id,monotone_id,rfl,MemLp.zero⟩
  obtain ⟨u,hu,_⟩ := hp.heat_exists ht x (u := 0) MemLp.zero
  refine ⟨u,ht,MemLp.zero.sub (dt_memLp hu.2.2.1 2),hu.2.2.1,hu.2.2.2.1,?_⟩
  intro s hs hst
  obtain ⟨v,l,F,hv,_,he⟩ := hu.balance hg hs hst le_rfl
  refine ⟨v,l,hv,?_⟩
  filter_upwards [he] with r hr
  have hh : F r = u r := Lp.ext hr.1
  rw [hh,force,Pi.zero_apply,map_zero] at hr
  rw [Pi.sub_apply,Pi.zero_apply]
  exact (sub_eq_zero.mp (by rw [show v r - (l r + (0-u r)) = v r-l r+u r by abel];exact hr.2))

namespace Response
variable (hu : Response T x f u) {j : Path g}

theorem heat (h : Response T x f u) : LinearHeat T x (f-u) u := h

include hu

theorem start : u 0 = x := hu.heat.initial
theorem time : 0 ≤ T := hu.heat.nonneg
theorem cont : ContinuousOn u (Icc 0 T) := hu.heat.continuous

theorem part (ha : 0 ≤ s) (ht : s ≤ t) (hb : t ≤ T) :
    Response (t-s) (u s) (offset s f) (offset s u) := hu.heat.part ha ht hb

theorem restrict (ha : 0 ≤ t) (hb : t ≤ T) : Response t x f u := hu.heat.restrict ha hb

theorem sub (hv : Response T y j v) : Response T (x-y) (f-j) (u-v) := by
  rw [Response,sub_sub_sub_comm]
  exact hu.heat.sub hv.heat

theorem neg : Response T (-x) (-f) (-u) := by
  rw [Response,show -f - -u = -(f-u) by abel]
  exact hu.heat.neg

theorem trace : ∀ s, 0 < s → s < T → ∃ v h, Derivatives s T u v h ∧
    ∀ᵐ t ∂dt s T, v t = h t+(f t-u t) := hu.heat.strong

theorem upper (hg : Allowed g) (hk : 0 ≤ k)
    (hx : ∀ᵐ ξ ∂dx g, x ξ ≤ k)
    (hf : ∀ᵐ t ∂dt 0 T, ∀ᵐ ξ ∂dx g, f t ξ ≤ k) : ∀ᵐ ξ ∂dx g, u T ξ ≤ k := by
  refine heat_upper hg hk hu.time hu.cont (by rwa [hu.start]) ?_
  intro s hs hst
  obtain ⟨v,l,hd,he⟩ := hu.trace s hs hst
  refine ⟨v,l,hd,?_⟩
  filter_upwards [he,ae_mono (dt_mono hs.le le_rfl) hf] with t h₁ h₂
  rw [h₁]
  filter_upwards [h₂,Lp.coeFn_add (l t) (f t-u t),Lp.coeFn_sub (f t) (u t)] with ξ hq ha hb
  rw [ha,Pi.add_apply,hb,Pi.sub_apply]
  exact fun h => add_le_of_nonpos_right (sub_nonpos.mpr (hq.trans h.le))

end Response

end PrincipalHeat
end HeatSelection.Switch
