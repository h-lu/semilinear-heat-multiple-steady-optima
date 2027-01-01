module

public import HeatProof.CubicReflection

/-!
# A periodic competitor supported by a genuine internally distributed input
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {T D A E N : ℝ} {n m i k : ℕ} {U V : ℕ → ℝ → ℝ}
variable {κ : Kernels} {β : ℝ} {X Y : H (segment r R)}
    {Y₀ V₀ L₀ D₀ F₀ : ℝ → ℝ → ℝ}
variable (hf : Gate R r f) (hu : HeatJets ε U) (hd : Scale ε (2*R+1))

include hf hu hd in
theorem reflect_motion (hg : Allowed (segment r R)) :
    Motion R r (cycle ε) (reflectSum (piece f R U))
      (reflectSum (piece f R (timeCoeff U))) (reflectSum (pieceXX f R U)) := by
  have hR : 0 < R := hg.outer_pos
  refine ⟨hg,cycle_pos hd.pos,(piece_cont hR hf.smooth.continuous (hu.main hd)).reflect,
    (piece_cont hR hf.smooth.continuous (hu.time hd)).reflect,
    (pieceXX_cont hf hu hd hR).reflect,?_,reflect_space hf hu hd hg,?_,
    fun t _ hx => reflect_outside hf hu hd hg.2.2.1 t hx⟩
  · intro t x hx
    exact (piece_time (f := f) hu hd hR hx t).add
      (piece_time hu hd hR (s := -x) ⟨neg_le_neg hx.2,neg_le.mp hx.1⟩ t)
  intro x _
  have ht := hu.periodic 0
  rw [zero_add] at ht
  simp only [reflectSum,piece,ht]

structure PeriodicExample (R r ε : ℝ) (U : ℕ → ℝ → ℝ)
    (Y : ℝ → ℝ → ℝ) (y : Path (segment r R)) (u : Input (segment r R)) : Prop where
  scale : Scale ε (2*R+1)
  jets : HeatJets ε U
  joint : Joint R Y
  state : Continuous y
  input : Continuous u
  value : ∀ t, read (y t) =ᵐ[dt (-R) R] Y t
  loop : ∀ (P : Problem (segment r R)), P.f = (fun t => t^3) → Loop P (cycle ε) u y
  sides : ∀ i t, ∀ s ∈ Icc 0 (R-r), face i R (Y t) s = series U t s

theorem periodic_example (hg : Allowed (segment r R)) :
    ∃ ε U Y y u, PeriodicExample R r ε U Y y u := by
  have hR : 0 < R := hg.outer_pos
  have hr : 0 < r := hg.2.2.1
  obtain ⟨ε,hd⟩ := scale_exists R hR
  obtain ⟨f,hf⟩ := gate_exists hg
  have hu := jets_exist hd.pos
  have hm := reflect_motion hf hu hd hg
  obtain ⟨u,y,cu,cy,hy,hl⟩ := hm.loop
  refine ⟨ε,wallCoeff (signal ε),_,y,u,hd,hu,hm.state,cy,cu,hy,hl,?_⟩
  intro i t s hs
  have he := reflect_piece hf hr (s := R-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
    (wallCoeff (signal ε)) t
  rw [sub_sub_cancel] at he
  cases i with
  | left =>
    rw [face,Side.atX,← neg_sub,reflect_even]
    exact he
  | right => exact he

end HeatSelection.Cubic
