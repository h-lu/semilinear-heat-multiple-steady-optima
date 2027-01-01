module

public import HeatProof.CollarCoefficients

/-!
# Two integrations for steady and inhomogeneous exterior profiles
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {ι : Type} {d M C k : ℝ} {n m : ℕ} {a b c e : ι → ℝ}
    {u v w h f j p q z y : ι → ℝ → ℝ}

theorem Size.state (hu : Size d 0 u) (hd : 0 < d) (hd' : d ≤ 1)
    (he : ∀ i, Equation 0 d (u i) (v i) (f i)) (hf : Size d 0 f)
    (h₀ : ∀ i, u i 0 = 0) :
    Coeff (fun i => v i 0) ∧ Size d 1 u := by
  have h := hf.twice he h₀
  have ha : Coeff (fun i => v i 0) := by
    obtain ⟨C,hC,hc⟩ := hu
    obtain ⟨K,hK,hk⟩ := h
    refine ⟨(C+K*d^2)/d,by positivity,?_⟩
    intro i
    have hdi := right_mem_Icc.mpr hd.le
    have h₁ := hc i d hdi
    have h₂ : |u i d-v i 0*d| ≤ K*d^2 := hk i d hdi
    rw [pow_zero,mul_one] at h₁
    rw [le_div_iff₀ hd,← abs_of_pos hd,← abs_mul]
    have hi := abs_sub (u i d) (u i d-v i 0*d)
    rw [sub_sub_cancel] at hi
    rw [abs_of_pos hd]
    exact hi.trans (add_le_add h₁ h₂)
  refine ⟨ha,((h.mono hd' (show 1 ≤ 0+2 by decide)).add (ha.monomial d 1)).congr ?_⟩
  intro i t _
  simp [term]

theorem scaled_arc_second (hd : 0 < d) (hd' : d ≤ 1) (hc : Coeff c)
    (hu : Size d 0 u) (h₀ : ∀ i, u i 0 = 0)
    (he : ∀ i, Equation 0 d (u i) (v i) (fun t => c i*u i t^3)) :
    ∃ b, Second d 1 u (fun i => v i 0) b := by
  have he' (i) : Equation 0 d (u i) (v i) (weight c (u*u*u) i) :=
    (he i).congr (Eventually.of_forall fun t => by simp [weight,pow_succ])
  obtain ⟨ha,hs⟩ := hu.state hd hd' he' (((hu.mul hu).mul hu).times hc) h₀
  have h := First.state (((hs.mul hs).mul hs).times hc) ha he' h₀ (fun _ => rfl)
  exact ⟨_,Second.state hd.le (((h.mul h hd').mul h hd').times hc) ha he' h₀ (fun _ => rfl)⟩

theorem arc_second (hd : 0 < d) (hd' : d ≤ 1) (hu : Size d 0 u)
    (he : ∀ i, Arc d (u i) (v i)) :
    ∃ b, Second d 1 u (fun i => v i 0) b := by
  apply scaled_arc_second hd hd' (Coeff.const 1) hu (fun i => (he i).wall)
  intro i
  simpa only [one_mul] using (he i).toEquation

theorem state_second (hd : 0 < d) (hd' : d ≤ 1) (hu : Size d 0 u)
    (hq : First d 2 q a) (hj : First d 3 j b)
    (he : ∀ i, Equation 0 d (u i) (v i) ((q*u+j) i))
    (h₀ : ∀ i, u i 0 = 0) :
    ∃ e, Second d 1 u (fun i => v i 0) e := by
  have hq' := hq.size hd'
  have hj' := hj.size hd'
  obtain ⟨ha,hs⟩ := hu.state hd hd' he
    (((hq'.mul hu).mono hd' (by decide)).add (hj'.mono hd' (by decide))) h₀
  have h := First.state ((hq'.mul hs).add hj') ha he h₀ (fun _ => rfl)
  exact ⟨_,Second.state hd.le ((hq.mul h hd').add hj) ha he h₀ (fun _ => rfl)⟩

end HeatSelection.Cubic
