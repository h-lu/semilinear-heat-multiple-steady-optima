module

public import HeatProof.SteadyCollar

/-!
# Exterior equations for static variations and the mean second variation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {ι : Type} {d M C k : ℝ} {n m : ℕ} {a b c e : ι → ℝ}
    {u v w h f j p q z y : ι → ℝ → ℝ}

theorem linear_collar (hd : 0 < d) (hd' : d ≤ 1) (hu : Size d 0 u)
    (hq : Second d 2 q a c) (hj : Second d 3 j b e)
    (he : ∀ i, Equation 0 d (u i) (v i) ((q*u+j) i)) (h₀ : ∀ i, u i 0 = 0) :
    (∃ k, Second d 1 u (fun i => v i 0) k) ∧
    Collar d u (fun i => v i 0) (fun i => a i*v i 0+b i) (fun _ => 1) := by
  obtain ⟨k,hk⟩ := state_second hd hd' hu (hq.first hd') (hj.first hd') he h₀
  refine ⟨⟨k,hk⟩,?_⟩
  have hm (i) : Equation 0 d (u i) (v i) (weight (fun _ => 1) (q*u+j) i) :=
    (he i).congr (Eventually.of_forall fun t => (one_mul _).symm)
  exact ((((hq.mul hk hd').add hj).collar hd.le _ hm h₀ (fun _ => rfl))).congr
    (fun i => one_mul _)

theorem homogeneous_collar (hd : 0 < d) (hd' : d ≤ 1) (hu : Size d 0 u)
    (hq : Second d 2 q a c)
    (he : ∀ i, Equation 0 d (u i) (v i) (fun t => q i t*u i t)) (h₀ : ∀ i, u i 0 = 0) :
    (∃ k, Second d 1 u (fun i => v i 0) k) ∧
    Collar d u (fun i => v i 0) (fun i => a i*v i 0) (fun _ => 1) := by
  have hz : Second d 3 (0 : ι → ℝ → ℝ) (fun _ => 0) (fun _ => 0) := by
    refine ⟨Coeff.const _,Coeff.const _,(Size.zero ι d 11).congr ?_⟩
    intros
    simp [term]
  have he' (i) : Equation 0 d (u i) (v i) ((q*u+0) i) := by
    rw [add_zero]; exact he i
  obtain ⟨h₁,h₂⟩ := linear_collar hd hd' hu hq hz he' h₀
  exact ⟨h₁,h₂.congr (fun _ => add_zero _)⟩

theorem potential_second (hd : 0 < d) (hd' : d ≤ 1)
    (hu : Size d 0 u) (he : ∀ i, Arc d (u i) (v i)) :
    ∃ k, Second d 2 (fun i t => 3*(u i t)^2) (fun i => 3*(v i 0)^2) k := by
  obtain ⟨b,hb⟩ := arc_second hd hd' hu he
  have hi := (hb.mul hb hd').times (Coeff.const 3)
  simp only [sq]
  exact ⟨_,hi⟩

theorem second_variation_collar (hd : 0 < d) (hd' : d ≤ 1)
    (hu : Size d 0 u) (hy : ∀ i, Arc d (u i) (v i))
    (hz : Size d 0 z) (hw : Second d 2 w a b)
    (he : ∀ i, Equation 0 d (z i) (h i)
      (fun t => 3*(u i t)^2*z i t + 6*u i t*w i t)) (h₀ : ∀ i, z i 0 = 0) :
    Collar d z (fun i => h i 0) (fun i => 3*(v i 0)^2*h i 0+6*v i 0*a i)
      (fun _ => 1) := by
  obtain ⟨e,he'⟩ := potential_second hd hd' hu hy
  obtain ⟨c,hc⟩ := arc_second hd hd' hu hy
  exact (linear_collar hd hd' hz he' ((hc.times (Coeff.const 6)).mul hw hd') he h₀).2

end HeatSelection.Cubic
