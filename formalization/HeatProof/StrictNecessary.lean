module

public import HeatProof.LoopScale

/-!
# Necessity of the strictly positive uniform frequency gap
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

theorem ExponentialDistance.strict (he : ExponentialDistance P) (hp : Model P)
    (hs : (optima P).Finite) (hw : a ∈ wells P) : StrictFrequency P a := by
  obtain ⟨c,b,ht⟩ := hp.triple hw
  obtain ⟨D⟩ := ht.linearized hp
  by_contra hn
  obtain ⟨ν,u,v,X,Y,hh,hX,hd⟩ := failed_direction ht hp D hn
  obtain ⟨C,_,hc⟩ := ht.wave_defect hp hh (he.interior.mean hp) hd
  have ha : Steady P a c := ht.1.1
  have hM := add_nonneg (norm_nonneg u) (norm_nonneg v)
  obtain ⟨R,J,_,hr,hj⟩ := ha.loop_bounds hp hM
  have hR : 0 ≤ max R 0 := le_max_right _ _
  obtain ⟨K,μ,hK,hμ,hrate⟩ := he.well_rate hp hs hw (hr.mono (le_max_left R 0)) hR
  have hg := gap_pos hp.geometry
  obtain ⟨α,hα,hα',hreg⟩ := shifted_regular hp.geometry D
    (show 0 < min (μ/2) (gap g/4) by positivity)
  obtain ⟨hμ',hg'⟩ := lt_min_iff.mp hα'
  obtain ⟨τ,hτ,hper⟩ := wave_period ν 2
  have hτ' : 0 < τ := by linarith
  have hL : 1 ≤ 2*τ := by linarith
  have hL' : 0 < 2*τ := by positivity
  have hper' : WavePeriod ν (2*τ) := by simpa only [Nat.cast_ofNat] using hper.nat_mul 2
  obtain ⟨δ,θ,hδ,hθ,hfloor⟩ := ht.loop_floor hp hreg hα hrate hK
    (by linarith only [hμ']) (by linarith only [hg']) hτ' le_rfl hL hR
    (add_nonneg (norm_nonneg c) hM)
  obtain ⟨L,hL₀,hl⟩ := hp.taylor_bound R
  obtain ⟨ε,hε,hε',h₁,h₂,h₃,h₄,h₅⟩ := small_amplitude hδ hθ
    (half_pos (norm_pos_iff.mpr hX)) J ‖ones g‖ (L*J^2*‖ones g‖/gap g) (2*τ*C)
  obtain ⟨y,hy,_⟩ := hp.loop_exists hL' (affine_mem (wave_cont ν u v) c ε (2*τ))
  have hb := hj hL (wave_bound ν u v) hε.le hε' hy
  have h₀ := (hb 0 (left_mem_Icc.mpr hL'.le)).1.mono (le_max_left R 0)
  have hu := (affineInput_bound c (wave_bound ν u v) hε.le hε').2
  have hclose (r) (h : r ∈ Icc 0 (2*τ)) :
      BoundedBy (y r-a) δ ∧ dist (y r) a < δ := by
    rw [dist_eq_norm]
    exact ⟨(hb r h).2.mono h₁.le,(hb r h).2.norm_le.trans_lt h₂⟩
  obtain ⟨hi,hret⟩ := wave_return hper hτ'
    (ha.loop_error hp (hh.wave_loop hper' hL'.le) hy hr hb hl hL₀) hε h₃
  have hlow := hfloor hy h₀ (Eventually.of_forall hu) hclose
    (mul_pos hε (half_pos (norm_pos_iff.mpr hX))) hi (fun r h => (hret r h).trans h₄)
  exact hlow.not_ge ((hc hL hper' hε.le hε' hy).trans h₅)

end HeatSelection
