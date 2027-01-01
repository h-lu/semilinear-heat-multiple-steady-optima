module

public import HeatProof.WavePrice

/-!
# Uniform strict frequency tests at both optimizers of the fixed problem
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Bounds.Valid
variable {D : Datum g} {b : Bounds D} {w : D.Well} {m : Margin b} (h : Valid m w)


variable {a p : H g} {c : U g}

include h

theorem lower_frequency (ht : Triple (D.task w.ε w.β) a c p)
    (J : Linearized (D.task w.ε w.β) a p) :
    FrequencyLower D.hg J (1/inputFactor m w) := by
  have hc : c = w.b ∨ c = 0 := (h.only ht.1).imp (congrArg Prod.snd) (congrArg Prod.snd)
  intro ν i j x y hh
  obtain ⟨C,_,he⟩ := ht.two_phases w.model hh
  obtain ⟨T,hT,hper⟩ := wave_period ν 1
  have hT' := one_pos.trans hT
  let k := inputFactor m w
  have hk : 0 < k := inputFactor_pos
  rw [one_div,inv_mul_le_iff₀ hk]
  change _ ≤ k * harmonicCost J i j x y
  by_contra! hn
  have hf : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 ∧
      (2*(‖i‖+‖j‖))*r ≤ w.d ∧ (k*2*C)*r < ‖i‖^2+‖j‖^2 - k*harmonicCost J i j x y := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
      eventually_linear_lt (2*(‖i‖+‖j‖)) w.d_pos,
      eventually_linear_lt (k*2*C) (sub_pos.mpr hn)] with r hr hr' hd he'
    exact ⟨hr,hr'.le,hd.le,he'⟩
  obtain ⟨r,hr,hr',hd,hl⟩ := hf.exists
  obtain ⟨Y,hY,_⟩ := w.model.loop_exists hT' (affine_mem (wave_cont ν i j) c r T)
  obtain ⟨Z,hZ,_⟩ := w.model.loop_exists hT' (affine_mem (wave_cont ν j (-i)) c r T)
  have hu := (h.waves hc hY hZ hr.le hd).trans
    (mul_le_mul_of_nonneg_left (he hT.le hper hr.le hr' hY hZ) hk.le)
  change T*(r^2*(‖i‖^2+‖j‖^2)) ≤ k*_ at hu
  linarith only [hu,mul_lt_mul_of_pos_left hl (mul_pos hT' (sq_pos_of_pos hr))]

theorem strict (ha : a ∈ wells (D.task w.ε w.β)) :
    StrictFrequency (D.task w.ε w.β) a := by
  obtain ⟨c,p,ht⟩ := w.model.triple ha
  obtain ⟨J⟩ := ht.linearized w.model
  exact (ht.freq_iff J w.model).mpr ⟨_,one_div_pos.mpr inputFactor_pos,h.lower_frequency ht J⟩

theorem both :
    StrictFrequency (D.task w.ε w.β) w.a ∧ StrictFrequency (D.task w.ε w.β) 0 :=
  ⟨h.strict (mem_wells_iff.mpr ⟨_,w.triple.1⟩),h.strict (mem_wells_iff.mpr ⟨_,w.range.zero⟩)⟩

end Datum.Bounds.Valid
end HeatSelection.Switch
