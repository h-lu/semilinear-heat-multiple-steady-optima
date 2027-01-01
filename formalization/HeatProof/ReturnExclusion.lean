module

public import HeatProof.PeakScale

/-!
# A lower bound on the cost of a small return from an almost steady orbit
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
variable {N A J d ε τ U : ℝ} {F : Path g} {V : Input g}

variable {α κ : ℝ} {X Y G : Path g} {hg : Allowed g}

variable {ρ θ E : ℝ}

theorem small_slope (hδ : 0 < δ) (hμ : 0 < μ) (hU : 0 < U) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ μ ∧ 2*κ^2*U+2*(δ/4) ≤ δ := by
  let κ := Real.sqrt (δ/(4*U))
  have hκ : 0 < κ := by unfold κ;positivity
  have he : 4*κ^2*U = δ := by
    rw [mul_comm (4:ℝ),mul_assoc,show κ^2 = δ/(4*U) from Real.sq_sqrt (by positivity),
      div_mul_cancel₀ _ (by positivity)]
  refine ⟨min κ μ,lt_min hκ hμ,min_le_right _ _,?_⟩
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (le_min hκ.le hμ.le) (min_le_left κ μ) 2) hU.le
  linarith only [h,he]

theorem Triple.no_return (ht : Triple P a c b) (hp : Model P)
    (hreg : RegularLine hp.geometry D (-α)) (hα : 0 < α) (hτ : 0 < τ)
    (hL : τ ≤ L) (S : ℝ) :
    ∃ B U δ θ : ℝ, 1 ≤ B ∧ L ≤ U ∧ 0 < δ ∧ 0 < θ ∧
      ∀ ⦃T E C ρ : ℝ⦄ ⦃u : Input g⦄ ⦃y p : Path g⦄,
        NearSystem hp L T u y p S C → U ≤ E → E ≤ T →
        (∀ r ∈ Icc 0 E, BoundedBy (y r-a) δ) →
        0 < ρ → ρ ≤ ‖y 0-a‖ → C ≤ θ*ρ^2 →
        (∀ r ∈ Icc 0 τ, dist (y (τ+r)) (y r) ≤ θ*ρ) →
        (∀ r ∈ Icc (E-B) E, expPair α r (y r-a) (p r-b) < ρ^2) → False := by
  have hl := hτ.trans_le hL
  obtain ⟨μ,B,hμ,hB,hpeak⟩ := hreg.peaks
  let U := τ+(L+B)+1
  have hA : τ ≤ L+B := by linarith only [hL,hB]
  have hU : τ+(L+B) < U := lt_add_one _
  have hU' : L ≤ U := by linarith only [hB,hτ,hU]
  have h₀ := hl.trans_le hU'
  obtain ⟨η,hη,hno⟩ := stable_no_peak hp hp.geometry D (ht.1.1.bound hp le_rfl)
    hα hτ hA hU
  obtain ⟨κ,hκ,hκ',hs⟩ := small_slope hη hμ h₀
  obtain ⟨δ,hδ,hf⟩ := ht.forced hp D S hκ
  refine ⟨B,U,δ,η/4,hB,hU',hδ,by positivity,?_⟩
  intro T E C ρ u y p hm he hT hy hρ hi hc hr htail
  obtain ⟨v,q,h,l,hx,hp',hres⟩ := hf hm hT hy
  have he' := h₀.le.trans he
  obtain ⟨d,t,hd,hd',ht₀,hlo,hb,hmax⟩ :=
    peak_scale α he' hρ (hx.primitive.continuous he') (hp'.primitive.continuous he') hi
  have hscaled := hres.scale d
  have hx' := hx.scale d
  have hp'' := hp'.scale d
  obtain ⟨_,_,hzero⟩ := hm.control_error hT d
  have hsuf := hscaled.suffix hl.le hzero hκ.le hκ'
  have ht₁ : t ≤ L+B := by
    rcases hpeak (hx'.restrict hl.le le_rfl) (hp''.restrict hl.le le_rfl) hsuf
      (fun r h => hb r (Icc_subset_Icc_left hl.le h)) hmax with h₁|h₂
    · linarith only [h₁]
    exact False.elim ((htail t ⟨by linarith only [h₂],ht₀.2⟩).not_ge hlo)
  obtain ⟨hG,hg,_⟩ := hm.control_error (he.trans hT) d
  have hgi := hg.trans (gradient_scale hd.le hd' (by positivity) hρ.le hc)
  have happ := hscaled.approx hx' hp'' h₀.le he hα.le hb hG hgi hs
  refine hno happ (fun r hr => hb r (Icc_subset_Icc_right he hr)) ?_ ⟨ht₀.1,ht₁⟩ hmax
  intro r h
  exact (return_scale a hd.le hd' (by positivity) (hr r h)).trans (by linarith only [hη])

end HeatSelection
