module

public import HeatProof.PairWall

/-!
# Strict interior negativity and the radius of the nonzero well
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable {D : Datum g} {w : ℕ → D.Well} {σ : ℕ → ℕ} {d : ℝ} {u : U g}


theorem Between.weaken {x : H g} {c C d E : ℝ} (hx : Between x c C) (hg : Allowed g)
    (hd : d ≤ c) (hE : C ≤ E) : Between x d E := by
  filter_upwards [hx,dx_ae g] with ξ h hξ
  have hp := ((wall_pos hg).mpr hξ).le
  exact ⟨(mul_le_mul_of_nonneg_right hd hp).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hE hp)⟩

structure Bounds (D : Datum g) where
  c : ℝ
  C : ℝ
  pos : 0 < c
  small : c ≤ 1
  large : 1 ≤ C
  state : Between D.Y (2*c) (C-c)
  adjoint : Between D.P (2*c) (C-c)

theorem bounds (D : Datum g) : Nonempty (Bounds D) := by
  obtain ⟨a,ha,hA⟩ := D.lower_Y
  obtain ⟨p,hp,hP⟩ := D.lower_P
  obtain ⟨M,hM,h⟩ := D.upper_P
  let c := min 1 (min (a/2) (p/2))
  have hc := (show c ≤ 1 from min_le_left _ _)
  have hc' : 0 < c := lt_min one_pos (lt_min (half_pos ha) (half_pos hp))
  let C := 1+D.ceiling+M
  have hD := D.ceiling_pos
  have hy : Between D.Y a D.ceiling :=
    (hA.and D.upper_Y).mono fun _ hx => ⟨hx.1,(le_abs_self _).trans hx.2⟩
  have hr : Between D.P p M := (hP.and h).mono fun _ hx => ⟨hx.1,(le_abs_self _).trans hx.2⟩
  have he := le_min_iff.mp (show c ≤ min (a/2) (p/2) from min_le_right _ _)
  exact ⟨⟨c,C,hc',hc,by unfold C; linarith,
    hy.weaken D.hg (by linarith only [he.1]) (by unfold C;linarith),
    hr.weaken D.hg (by linarith only [he.2]) (by unfold C;linarith)⟩⟩

def Bounds.Fits (b : Bounds D) (w : D.Well) :=
  Between (-w.A) b.c b.C ∧ Between (-w.R) b.c b.C

theorem AxisLimit.fits (h : AxisLimit w u) (b : Bounds D) :
    ∀ᶠ n in atTop, b.Fits (w n) := by
  have hp := mul_pos two_pos b.pos
  have hv := (near_wall hp b.state h.state_wall).and (near_wall hp b.adjoint h.costate_wall)
  simpa only [Bounds.Fits,show 2*b.c/2 = b.c by ring,sub_add_cancel] using hv

theorem Bounds.Fits.negative {b : Bounds D} {w : D.Well} (h : b.Fits w) :
    Negative w.a := by
  obtain ⟨A,hA⟩ := graph_values D.hg w.state_graph
  have hv : Values (defining g) (wall g) := by
    simpa only [mul_one,defining] using values_smooth D.hg
      (X := (1 : Space g → ℝ)) contDiff_const
  let c := -(w.d*b.c)
  have hl : ∀ᵐ ξ ∂dx g, w.a ξ ≤ (c • defining g) ξ := by
    filter_upwards [h.1,Lp.coeFn_neg w.A,Lp.coeFn_smul w.d⁻¹ w.a,
      Lp.coeFn_smul c (defining g),hv.ae] with ξ hx hn hs he hv'
    have hi := hx.1
    rw [hn,Pi.neg_apply,Well.A,hs,Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,← neg_div,
      le_div_iff₀ w.d_pos] at hi
    rw [he,Pi.smul_apply,smul_eq_mul,← hv']
    unfold c
    linarith only [hi]
  refine ⟨A,hA.cont,hA.ae,hA.wall,?_⟩
  intro ξ hξ
  exact lt_of_le_of_lt (hA.le (hv.smul c) hl ξ hξ)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos w.d_pos b.pos)) ((wall_pos D.hg).mpr hξ))

theorem AxisLimit.radius (h : AxisLimit w u) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n in atTop, ∃ k, 0 ≤ k ∧ k < K ∧ BoundedBy (w n).a k := by
  have hl := h.scale.const_mul (size g)
  rw [mul_zero] at hl
  exact (hl.eventually (gt_mem_nhds hK)).mono fun n hn =>
    ⟨_,(mul_pos (size_pos D.hg) (w n).d_pos).le,hn,(w n).bounded⟩

end Datum
end HeatSelection.Switch
