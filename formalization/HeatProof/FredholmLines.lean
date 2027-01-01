module

public import HeatProof.SpectrumSmall
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Selection of vertical lines for an affine compact operator pencil
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E →L[ℂ] E}

theorem spectrum_countable (h : IsCompactOperator T) :
    {z : ℂ | z ≠ 0 ∧ Module.End.HasEigenvalue T.toLinearMap z}.Countable := by
  refine (Set.countable_iUnion (fun n : ℕ =>
    (spectrum_finite h (Interpolation.mesh_pos n)).countable)).mono ?_
  rintro z ⟨hz,hz'⟩
  obtain ⟨n,hn⟩ := (Interpolation.mesh_tendsto.eventually_lt_const (norm_pos_iff.mpr hz)).exists
  exact mem_iUnion.mpr ⟨n,hn.le,hz'⟩

theorem affine_line [CompleteSpace E] {B K : E →L[ℂ] E} {z₀ : ℂ} {μ : ℝ}
    (hb : IsCompactOperator B) (hk : IsCompactOperator K)
    (h : ∀ x, x = B x + z₀ • K x → x = 0) (hμ : 0 < μ) :
    ∃ α : ℝ, 0 < α ∧ α < μ ∧ ∀ z : ℂ, z.re = -α → ∀ x, x = B x + z • K x → x = 0 := by
  let A := B + z₀ • K
  have ha : IsCompactOperator A := hb.add (hk.smul z₀)
  have hu : IsUnit (1 - A) := by
    have hr := (ha.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℂ) ≠ 0)).resolve_left
      (by
        intro he
        obtain ⟨x,hx⟩ := he.exists_hasEigenvector
        have hx' : A x = (1:ℂ) • x := hx.apply_eq_smul
        rw [one_smul] at hx'
        exact hx.2 (h _ hx'.symm))
    change IsUnit (algebraMap ℂ _ 1 - A) at hr
    rwa [map_one] at hr
  obtain ⟨S,hS⟩ := hu.exists_left_inv
  let T := S.comp K
  have ht : IsCompactOperator T := hk.clm_comp S
  let f (u : ℂ) := -(z₀ + u⁻¹).re
  obtain ⟨α,hα,h₁,h₂⟩ := (((spectrum_countable ht).image f).dense_compl ℝ).exists_between hμ
  refine ⟨α,h₁,h₂,fun z hz x hx => ?_⟩
  by_cases he : z = z₀
  · exact h x (he ▸ hx)
  by_contra hx'
  have hn := sub_ne_zero.mpr he
  have hv : (1-A) x = (z-z₀) • K x := by
    change x - (B x + z₀ • K x) = _
    rw [sub_smul,sub_eq_iff_eq_add]
    exact hx.trans (by abel)
  have hw : (z-z₀) • T x = x := by
    change (z-z₀) • S (K x) = _
    rw [← map_smul,← hv,← mul_apply_eq_comp,hS,one_apply_eq_self]
  have hh : Module.End.HasEigenvalue T.toLinearMap (z-z₀)⁻¹ := by
    have hX : Module.End.HasEigenvector T.toLinearMap (z-z₀)⁻¹ x := by
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hx'⟩
      change T x = _
      exact (inv_smul_eq_iff₀ hn).mpr hw.symm |>.symm
    exact Module.End.hasEigenvalue_iff.mpr (fun h₀ => hx' (Submodule.mem_bot ℂ |>.mp (h₀ ▸ (show x ∈ Module.End.eigenspace T.toLinearMap _ from hX.1))))
  apply hα
  exact ⟨_,⟨inv_ne_zero hn,hh⟩,by simp only [f,inv_inv,add_sub_cancel,hz,neg_neg]⟩

end HeatSelection
