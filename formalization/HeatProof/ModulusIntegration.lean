module

public import HeatProof.ModulusScale

/-!
# Integration rules for the harmonic amplitude equations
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

theorem First.primitive (hf : First d n f a) (hd : 0 ≤ d)
    (hu : ∀ i, Primitive 0 d (u i) (f i)) (h₀ : ∀ i, u i 0 = 0) :
    First d (n+1) u (anti a n) := by
  have hm i := (hu i).sub (primitive_term hd a n i)
  refine ⟨hf.main.anti n,?_⟩
  have he := hf.err.integrate (u := u-term (anti a n) (n+1)) hm (fun i => by simp [h₀])
  rwa [show n+4+1 = n+1+4 by omega] at he

theorem Second.primitive (hf : Second d n f a b) (hd : 0 ≤ d)
    (hu : ∀ i, Primitive 0 d (u i) (f i)) (h₀ : ∀ i, u i 0 = 0) :
    Second d (n+1) u (anti a n) (anti b (n+4)) := by
  have hm i := ((hu i).sub (primitive_term hd a n i)).sub (primitive_term hd b (n+4) i)
  refine ⟨hf.main.anti n,hf.next.anti (n+4),?_⟩
  have he := hf.err.integrate
    (u := u-term (anti a n) (n+1)-term (anti b (n+4)) (n+4+1)) hm (fun i => by simp [h₀])
  rwa [show n+8+1 = n+1+8 by omega,show n+4+1 = n+1+4 by omega] at he

theorem Size.leading (hv : Size d 3 v) (hd : 0 ≤ d) (hu : Size d 0 u)
    (he : ∀ i, Primitive 0 d (u i) (v i)) : First d 0 u (fun i => u i 0) := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨⟨C,hC,fun i => by simpa only [pow_zero,mul_one] using h i 0 (left_mem_Icc.mpr hd)⟩,(hv.primitive he).congr ?_⟩
  intro i t _
  simp [term]

theorem First.leading (hv : First d 3 v a) (hd : 0 ≤ d) (hd' : d ≤ 1) (hu : Size d 0 u)
    (he : ∀ i, Primitive 0 d (u i) (v i)) : Second d 0 u (fun i => u i 0) (anti a 3) := by
  have hm := (hv.size hd').leading hd hu he
  have h := hv.err.primitive (u := u-term (anti a 3) 4)
    (fun i => (he i).sub (primitive_term hd a 3 i))
  refine ⟨hm.main,hv.main.anti 3,h.congr ?_⟩
  intro i t _
  simp [term]
  ring

theorem First.plus_four (hu : First d 0 u a) (hv : Size d 4 v) :
    First d 0 (u+v) a := by
  refine ⟨hu.main,(hu.err.add hv).congr ?_⟩
  intro i t _
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

theorem Second.plus_four (hu : Second d 0 u a b) (hv : First d 4 v c) :
    Second d 0 (u+v) a (b+c) := by
  refine ⟨hu.main,hu.next.add hv.main,(hu.err.add hv.err).congr ?_⟩
  intro i t _
  simp only [Pi.add_apply,Pi.sub_apply,term,zero_add]
  ring

theorem Second.congr_coeff (hu : Second d n u a b) (h : ∀ i, a i = c i) :
    Second d n u c b := by rwa [← funext h]

end HeatSelection.Cubic
