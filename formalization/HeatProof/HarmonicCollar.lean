module

public import HeatProof.ModulusExpansion

/-!
# Joint frequency bounds and the difference between two steady states
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {ι : Type} {d M C k : ℝ} {n m : ℕ} {a b c e : ι → ℝ}
    {u v w h f j p q z y : ι → ℝ → ℝ}

variable {V S D J Q : ι → ℝ → ℝ} {ν : ι → ℝ}

variable {X Y W : ι → ℝ → ℝ}

theorem harmonic_collar (hd : 0 < d) (hd' : d ≤ 1)
    (hu : Size d 0 u) (hy : ∀ i, Arc d (u i) (v i))
    (ho : ∀ i, Oscillation (2*(2*(2*d))) (ν i) (fun t => 3*u i t^2)
      (X i) (Y i) (V i) (W i))
    (hX : Size (2*(2*(2*d))) 0 X) (hY : Size (2*(2*(2*d))) 0 Y)
    (hz : Size d 0 z) (he : ∀ i, Equation 0 d (z i) (h i)
      (fun t => 3*u i t^2*z i t + 6*u i t*(X i t^2+Y i t^2)))
    (h₀ : ∀ i, z i 0 = 0) :
    Collar d z (fun i => h i 0)
      (fun i => 3*v i 0^2*h i 0 + 6*v i 0*(V i 0^2+W i 0^2)) (fun _ => 1) := by
  obtain ⟨_,hq⟩ := potential_second hd hd' hu hy
  have hs i := (ho i).system (by positivity)
  obtain ⟨_,hm⟩ := modulus_second hd hd' hs (hq.first hd')
    ((hX.mul hX).add (hY.mul hY))
  refine (second_variation_collar hd hd' hu hy hz hm
    (fun i => (he i).congr (Eventually.of_forall fun t => ?_)) h₀).congr (fun i => ?_)
  all_goals simp only [sq]

theorem secant_collar (hd : 0 < d) (hd' : d ≤ 1)
    (hu : Size d 0 u) (hy : ∀ i, Arc d (u i) (v i))
    (hw : Size d 0 w) (hp : ∀ i, Arc d (w i) (p i))
    (hX : Size d 0 X)
    (ho : ∀ i, Equation 0 d (X i) (V i)
      (fun t => (w i t^2 + w i t*u i t + u i t^2)*X i t))
    (hx : ∀ i, X i 0 = 0)
    (hz : Size d 0 z) (he : ∀ i, Equation 0 d (z i) (h i)
      (fun t => 3*u i t^2*z i t + 2*(2*u i t+w i t)*X i t^2))
    (h₀ : ∀ i, z i 0 = 0) :
    Collar d z (fun i => h i 0)
      (fun i => 3*v i 0^2*h i 0 + 2*(2*v i 0+p i 0)*V i 0^2) (fun _ => 1) := by
  obtain ⟨_,hq⟩ := potential_second hd hd' hu hy
  obtain ⟨_,ha⟩ := arc_second hd hd' hu hy
  obtain ⟨_,hb⟩ := arc_second hd hd' hw hp
  have hf := ((hb.mul hb hd').add (hb.mul ha hd')).add (ha.mul ha hd')
  simp only [sq] at ho
  obtain ⟨⟨_,hV⟩,_⟩ := homogeneous_collar hd hd' hX hf ho hx
  have hj := ((((ha.times (Coeff.const 2)).add hb).times (Coeff.const 2)).mul (hV.mul hV hd') hd')
  refine (linear_collar hd hd' hz hq hj
    (fun i => (he i).congr (Eventually.of_forall fun t => ?_)) h₀).2.congr (fun i => ?_)
  all_goals simp only [Pi.add_apply,Pi.mul_apply,weight,sq]

end HeatSelection.Cubic
