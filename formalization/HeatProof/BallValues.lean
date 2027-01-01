module

public import HeatProof.ShiftedPath

/-!
# Uniform bounds and the continuous zero boundary representative
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


variable {X Y : Space g → ℝ} {x y z : H g} {C t : ℝ}

structure Values (x : H g) (X : Space g → ℝ) : Prop where
  cont : ContinuousOn X (closure (domain g))
  ae : X =ᵐ[dx g] x
  wall : ∀ ξ ∈ frontier (domain g), X ξ = 0

theorem Values.sub (hx : Values x X) (hy : Values y Y) : Values (x-y) (X-Y) :=
  ⟨hx.cont.sub hy.cont,(hx.ae.sub hy.ae).trans (Lp.coeFn_sub _ _).symm,
    fun ξ hξ => by rw [Pi.sub_apply,hx.wall ξ hξ,hy.wall ξ hξ,sub_self]⟩

theorem Values.le (hx : Values x X) (hy : Values y Y)
    (hle : ∀ᵐ ξ ∂dx g, x ξ ≤ y ξ) (ξ : Space g) (hξ : ξ ∈ domain g) :
    X ξ ≤ Y ξ := by
  have he : (fun z => min (X z) (Y z)) =ᵐ[dx g] X := by
    filter_upwards [hx.ae,hy.ae,hle] with z ha hb hc using min_eq_left (ha.trans_le
      (hc.trans_eq hb.symm))
  have hX := hx.cont.mono (subset_closure (s := domain g))
  have hY := hy.cont.mono (subset_closure (s := domain g))
  exact min_eq_left_iff.mp (Measure.eqOn_of_ae_eq he (hX.inf hY) hX
    (by rw [(domain_open g).interior_eq]; exact subset_closure) hξ)

theorem Values.bound (hx : Values x X) (hb : BoundedBy x C) (hc : 0 ≤ C)
    (ξ : Space g) (hξ : ξ ∈ closure (domain g)) : |X ξ| ≤ C := by
  by_cases hi : ξ ∈ domain g
  · have he : (fun z => min |X z| C) =ᵐ[dx g] (fun z => |X z|) := by
      filter_upwards [hx.ae,hb] with z ha hd
      rw [ha,min_eq_left hd]
    have hX := (hx.cont.mono (subset_closure (s := domain g))).abs
    exact min_eq_left_iff.mp (Measure.eqOn_of_ae_eq he (hX.inf continuousOn_const) hX
      (by rw [(domain_open g).interior_eq]; exact subset_closure) hi)
  rw [hx.wall ξ ⟨hξ,fun he => hi (interior_subset he)⟩,abs_zero]
  exact hc

theorem stationary_linear (hd : Dirichlet x y) (ht : 0 ≤ t) :
    LinearHeat t x (fun _ => -y) (fun _ => x) :=
  ⟨ht,memLp_const _,continuousOn_const,rfl,fun s _ _ =>
    ⟨_,_,hd.frozen s t,Eventually.of_forall fun _ => (add_neg_cancel _).symm⟩⟩

theorem graph_bound (hg : Allowed g) (hd : Dirichlet x y) (ht : 0 < t) (ht' : t ≤ 1) :
    BoundedBy x (nashFactor g * fourth t * (‖x‖/t+10*‖y‖)) :=
  (stationary_linear hd ht.le).lag_bound hg ht ht'
    (Eventually.of_forall fun _ => (norm_neg _).le) (norm_nonneg y)

theorem graph_uniform (hg : Allowed g) (hd : Dirichlet x y) :
    BoundedBy x (nashFactor g * (‖x‖+10*‖y‖)) := by
  simpa only [fourth_one,mul_one,div_one] using graph_bound hg hd zero_lt_one le_rfl

theorem values_smooth (hg : Allowed g) (hX : ContDiff ℝ ∞ X) :
    Values (field (wall g * X) ((wall_smooth g).mul hX).continuous) (wall g * X) := by
  refine ⟨((wall_smooth g).mul hX).continuous.continuousOn,field_ae.symm,?_⟩
  intro ξ hξ
  rw [domain,frontier_ball _ hg.outer_pos.ne',Metric.mem_sphere,dist_zero_right] at hξ
  rw [Pi.mul_apply,wall,hξ,sub_self,zero_mul]

end HeatSelection.Switch
