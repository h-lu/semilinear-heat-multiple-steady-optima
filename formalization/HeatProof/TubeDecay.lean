module

public import HeatProof.Motion

/-!
# Exponential residence of bounded solutions in a single state tube
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T r μ η C δ R S K B L : ℝ}
    {y z p v q h l : Path g} {u : Input g} {w : Representative g} {c : U g}
    {D : Linearized P a b} {hp : Model P}

theorem BoundedBy.sub (hx : BoundedBy x R) (ha : BoundedBy a S) : BoundedBy (x-a) (R+S) := by
  filter_upwards [hx,ha,Lp.coeFn_sub x a] with ξ h₁ h₂ h₃
  rw [h₃,Pi.sub_apply]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

theorem BoundedBy.eLp (hx : BoundedBy (x-a) R) :
    eLpNorm (fun ξ => x ξ - a ξ) ∞ (dx g) ≤ ENNReal.ofReal R := by
  rw [eLpNorm_exponent_top (f := fun ξ => x ξ - a ξ) ((Lp.aestronglyMeasurable x).sub (Lp.aestronglyMeasurable a))]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hx,Lp.coeFn_sub x a] with ξ h₁ h₂
  rw [h₂,Pi.sub_apply] at h₁
  exact h₁

theorem Triple.bound (ht : Triple P a c b) (hp : Model P) :
    ∃ B : ℝ, 0 ≤ B ∧ BoundedBy a B ∧ BoundedBy b B := by
  have ha := ht.1.1.bound hp le_rfl
  obtain ⟨A,hA,hb⟩ := ht.2.1.bounded hp
  exact ⟨_,hA.trans (le_max_right _ _),ha.mono (le_max_left _ _),hb.mono (le_max_right _ _)⟩

theorem Triple.decay (ht : Triple P a c b) (hp : Model P) (hf : StrictFrequency P a)
    (hS : 0 ≤ S) :
    ∃ δ K μ : ℝ, 0 < δ ∧ 0 < K ∧ 0 < μ ∧
      ∀ ⦃s T : ℝ⦄ ⦃y p : Path g⦄, Motion hp s T y p →
        (∀ t ∈ Icc s T, BoundedBy (y t) S) → (∀ t ∈ Icc s T, BoundedBy (p t) S) →
        (∀ t ∈ Icc s T, BoundedBy (y t-a) δ) →
        ∀ t ∈ Icc s T, BoundedBy (y t-a) (layers K μ s T t) ∧
          BoundedBy (p t-b) (layers K μ s T t) := by
  obtain ⟨D⟩ := ht.linearized hp
  obtain ⟨d,hd,h⟩ := (ht.freq_iff D hp).mp hf
  obtain ⟨C,hC,hb⟩ := h.estimate hp hd
  let μ := Real.sqrt (1/(12*C))
  have hμ : 0 < μ := by unfold μ;positivity
  have h₀ : 12*C*μ^2 ≤ 1 := by
    rw [show μ^2 = 1/(12*C) from Real.sq_sqrt (by positivity)]
    exact (le_div_iff₀' (by positivity : 0 < 12*C)).mp le_rfl
  obtain ⟨B,hB,ha,hb'⟩ := ht.bound hp
  obtain ⟨δ,hδ,h₁⟩ := ht.linearize hp D S hμ
  obtain ⟨K,hK,h₂⟩ := hb.decay hC hμ h₀ (add_nonneg hS hB)
  refine ⟨δ,K,μ,hδ,hK,hμ,?_⟩
  intro s T y p hm hy hp' he
  obtain ⟨_,_,_,_,hx,hp'',hr⟩ := h₁ hm hy he
  exact h₂ hx hp'' hr (fun _ ht => (hy _ ht).sub ha) (fun _ ht => (hp' _ ht).sub hb')

theorem Represents.residence (hw : Represents T u p w) (hg : Allowed g)
    (ht : Triple P a c b) (hK : 0 ≤ K)
    (hb : ∀ t ∈ Icc 0 T, BoundedBy (y t-a) (layers K μ 0 T t) ∧
        BoundedBy (p t-b) (layers K μ 0 T t)) :
    Residence P a (3*K) μ 0 T y w p := by
  refine ⟨c,b,ht,fun t h => ?_⟩
  obtain ⟨hy,hp⟩ := hb t h
  have hu : eLpNorm (fun ξ => w t ξ - c ξ) ∞ (du g) ≤ ENNReal.ofReal (layers K μ 0 T t) := by
    rw [eLpNorm_exponent_top (f := fun ξ => w t ξ - c ξ)
      ((Lp.aestronglyMeasurable (w t)).sub (Lp.aestronglyMeasurable c))]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hw.2.2 t h,ht.2.2,ae_mono (du_le_dx hg) hp,
      ae_mono (du_le_dx hg) (Lp.coeFn_sub (p t) b)] with ξ h₁ h₂ h₃ h₄
    rw [h₄,Pi.sub_apply] at h₃
    rw [h₁,h₂,neg_sub_neg,Real.norm_eq_abs,abs_sub_comm]
    exact h₃
  have hl := layers_nonneg hK μ 0 T t
  refine (add_le_add (add_le_add hy.eLp hu) hp.eLp).trans_eq ?_
  rw [← ENNReal.ofReal_add hl hl,← ENNReal.ofReal_add (add_nonneg hl hl) hl]
  congr 1
  unfold layers
  ring

end HeatSelection
