module

public import HeatProof.SuffixPrice

/-!
# Differentiable upper supports in the horizon variable via an interior cut
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {hp : Model P} {T s t r L M S R C A B : ℝ} {x c d : H g}
    {u : Input g} {y p v q l : Path g}


def UpperTouch (f : ℝ → ℝ) (T k : ℝ) : Prop :=
  ∃ j, HasDerivAt j k T ∧ j T = f T ∧ ∀ᶠ t in 𝓝 T, f t ≤ j t

theorem UpperTouch.translate {f : ℝ → ℝ} (h : UpperTouch (fun t => f (t+(T-s))) s L) :
    UpperTouch f T L := by
  obtain ⟨j,hd,he,hh⟩ := h
  let z := fun t => t-(T-s)
  have hz : HasDerivAt z 1 T := (hasDerivAt_id' T).sub_const _
  have ht : z T = s := sub_sub_cancel _ _
  refine ⟨j ∘ z,by simpa using hd.comp_of_eq T hz ht.symm,?_,?_⟩
  · simpa only [Function.comp_apply,ht,add_sub_cancel] using he
  filter_upwards [(show Tendsto z (𝓝 T) (𝓝 s) from ht ▸ hz.continuousAt.tendsto).eventually hh] with r hr
  simpa only [z,sub_add_cancel,Function.comp_apply] using hr

theorem UpperTouch.subtract {f : ℝ → ℝ} (h : UpperTouch f T L) (a : ℝ) :
    UpperTouch (fun t => f t-a*t) T (L-a) := by
  obtain ⟨j,hd,he,hh⟩ := h
  refine ⟨fun t => j t-a*t,by simpa only [mul_one,Pi.sub_apply] using! hd.sub ((hasDerivAt_id' T).const_mul a),
    by simp only [he],hh.mono fun t ht => sub_le_sub_right ht (a*t)⟩

theorem cost_derivative (hp : Model P) (hy : Heat P T x u y) :
    ∀ᵐ r ∂dt 0 T, HasDerivAt (fun t => cost P t u y) (running P (y r) (u r)) r := by
  have hc : Primitive 0 T (fun t => cost P t u y) (fun t => running P (y t) (u t)) := by
    refine ⟨hy.running_integrable hp,fun r _ => ?_⟩
    simp only [cost_zero_time,zero_add]
    rfl
  exact hc.hasDeriv hy.1

theorem System.time_support (h : System hp T x u y p S) (ho : Optimal P T x u y)
    (hS : 0 ≤ S) (hs : s ∈ Ioo 0 T)
    (hy : HasDerivAt y c s) (hc : HasDerivAt (fun t => cost P t u y) L s) :
    UpperTouch (fun t => value P t x) T (L+⟪p s,c⟫_ℝ) := by
  obtain ⟨C,hh⟩ := h.tail_support ho hS hs
  have he := hy.sub_const (y s)
  have hd := (hasDerivAt_const s (p s)).inner ℝ he
  have ht := ((hc.add_const (value P (T-s) (y s))).add hd).add (he.norm_sq.const_mul C)
  apply UpperTouch.translate (s := s)
  refine ⟨fun t => cost P t u y+value P (T-s) (y s)+⟪p s,y t-y s⟫_ℝ+C*‖y t-y s‖^2,?_,?_,?_⟩
  · simpa only [sub_self,inner_zero_left,inner_zero_right,add_zero,mul_zero,Pi.add_apply] using! ht
  · simp only [add_sub_cancel,sub_self,inner_zero_right,add_zero,norm_zero,
      zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact (ho.split_value hp (Ioo_subset_Icc_self hs)).symm
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t h₁
  have hv := (h.state.restrict hp.geometry h₁.1.le h₁.2.le).join_value hp (sub_nonneg.mpr hs.2.le)
  linarith only [hv,hh _ (h.stateBound _ (Ioo_subset_Icc_self h₁))]

end HeatSelection
