module

public import HeatProof.ReturnExclusion

/-!
# A quadratic lower bound for the excess of a near-returning loop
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
variable {M ν : ℝ}

theorem Triple.loop_floor (ht : Triple P a c b) (hp : Model P)
    (hreg : RegularLine hp.geometry D (-α)) (hα : 0 < α)
    (hrate : WellRate P a R K μ) (hK : 0 < K) (hμ : 2*α < μ)
    (hg : 4*α < gap g) (hτ : 0 < τ) (hτ' : 2*τ ≤ L) (hL : 1 ≤ L)
    (hR : 0 ≤ R) (hM : 0 ≤ M) :
    ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ ∀ ⦃ρ : ℝ⦄ ⦃u : Input g⦄ ⦃y : Path g⦄,
      Loop P L u y → BoundedBy (y 0) R → (∀ᵐ r ∂dt 0 L, ‖u r‖ ≤ M) →
      (∀ r ∈ Icc 0 L, BoundedBy (y r-a) δ ∧ dist (y r) a < δ) →
      0 < ρ → ρ ≤ ‖y 0-a‖ → (∀ r ∈ Icc 0 τ, dist (y (τ+r)) (y r) ≤ θ*ρ) →
      θ*ρ^2 < excess P L u y := by
  obtain ⟨S,d,hS,hd,hs⟩ := hp.near_system hR hM
  obtain ⟨B,U,δ,θ,hB,hU,hδ,hθ,hno⟩ :=
    ht.no_return (L := L) hp hreg hα hτ (by linarith only [hτ,hτ']) S
  obtain ⟨η,hη,hclose⟩ := ht.1.1.join_close hp hS hδ
  obtain ⟨J,hJ⟩ := ht.tail_pair hp S
  obtain ⟨β,E,hβ,hE,htail⟩ := hrate.tail hK.le (by linarith only [hα,hμ]) hη
  let ζ := min θ (d*θ/2)
  have hζ : 0 < ζ := lt_min hθ (by positivity)
  refine ⟨min δ (min η β),ζ,by positivity,hζ,?_⟩
  intro ρ u y hy hx hu hnear hρ hi hr
  by_contra! hc
  have hlim := tailBound_zero hμ hg K J (S*‖ones g‖+‖b‖) L
  obtain ⟨N,hN,hN',hN'',hlt⟩ := ((eventually_ge_atTop E).and ((eventually_ge_atTop B).and
    ((eventually_ge_atTop U).and (hlim.eventually_lt_const (sq_pos_of_pos hρ))))).exists
  have hn := hE.trans_le hN
  obtain ⟨T,hT,v,z,p,hopt,hm⟩ := ((eventually_ge_atTop (6*N)).and
    (hs hy hx hu (mul_pos hζ (sq_pos_of_pos hρ)) hc)).exists
  have h₀ := (hnear 0 (left_mem_Icc.mpr hy.1.le)).2
  obtain ⟨hz,hend⟩ := htail (L := L) (y := y) hN hT hx
    (h₀.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hopt
  have h1 : L+3*N ≤ L+T := by linarith only [hT,hn]
  have hb := hJ hm hy.1.le hn.le h1 hα.le hend
  have h2 := hclose hm hL (by linarith only [hT,hn] : 2*N ≤ T) (fun r h =>
    ⟨(hnear r h).1.mono (min_le_left _ _),(hnear r h).2.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))⟩) hz
  refine hno hm (by linarith only [hN'',hn,hL] : U ≤ L+2*N)
    (by linarith only [h1,hn]) h2 hρ ?_ ?_ ?_ ?_
  · rwa [join_left (left_mem_Icc.mpr hy.1.le)]
  · apply (div_le_iff₀ hd).mpr
    have hζ' : ζ ≤ d*θ/2 := min_le_right _ _
    linarith only [mul_le_mul_of_nonneg_right hζ' (sq_nonneg ρ)]
  · intro r h
    rw [join_left (show τ+r ∈ Icc 0 L from
        ⟨add_nonneg hτ.le h.1,by linarith only [hτ',h.2]⟩),
      join_left (show r ∈ Icc 0 L from ⟨h.1,by linarith only [hτ,hτ',h.2]⟩)]
    exact (hr r h).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le)
  intro r h
  exact (hb r ⟨by linarith only [h.1,hN'],h.2⟩).trans_lt hlt

end HeatSelection
