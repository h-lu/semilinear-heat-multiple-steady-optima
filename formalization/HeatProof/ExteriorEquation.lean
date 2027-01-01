module

public import HeatProof.Sides

/-!
# Removing the control from exterior subintervals
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {n m : ℕ} {ψ φ : ℝ → ℝ}
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}
variable {A B Z H₁ H₂ J : H (segment r R)} {F G I : U (segment r R)}
    {P : Problem (segment r R)} {hp : Model P}
    {D : Linearized (κ.problem R r β θ M η) A B}
variable {x Q : ℝ → ℝ}
variable {ρ e σ' τ : ℕ → ℝ} {σ ι : ℕ → ℕ} {U₁ U₂ V₁ V₂ : ℕ → ℝ → ℝ}
variable {i : Side} {d₁ d₂ : Side → ℝ → ℝ} {g₁ g₂ : ℕ → ℝ → ℝ}

theorem Line.outside (he : Line F u v f) (ha : -R ≤ a) (hb : b ≤ R)
    (hout : b ≤ -r ∨ r ≤ a) : Equation a b u v f := by
  apply (he.restrict ha hb).congr
  filter_upwards [dt_ae_closed a b] with t ht
  have hn : t ∉ Ioo (-r) r := by
    intro ht'
    rcases hout with h|h
    · exact ht'.1.not_ge (ht.2.trans h)
    exact ht'.2.not_ge (h.trans ht.1)
  rw [applied,indicator_of_notMem hn,sub_zero]

theorem Line.exterior (he : Line F u v f) (i : Side) (hd : d ≤ R-r) :
    Equation 0 d (face i R u) (inward i R v) (face i R f) := by
  have hr : 0 < r := he.geom.2.2.1
  have hR := he.positive
  cases i with
  | left =>
    have h := he.outside (a := -R+0) (b := -R+d) (by linarith) (by linarith)
      (Or.inl (by linarith))
    have h' : Equation 0 d (offset (-R) u) (offset (-R) v) (offset (-R) f) :=
      ⟨h.first.offset,h.second.offset⟩
    unfold face Side.atX inward
    unfold offset at h'
    simpa only [sub_eq_neg_add] using h'
  | right =>
    have h := he.outside (a := R-d) (b := R-0) (by linarith) (by linarith)
      (Or.inr (by linarith))
    refine ⟨scalar_reverse h.first,?_⟩
    have hj := (scalar_reverse h.second).neg
    simp only [Pi.neg_apply,neg_neg] at hj
    exact hj

theorem Line.split (he : Line F u v f) :
    inward .left R v 0 + inward .right R v 0 + (∫ t, f t ∂dt (-R) R) = mass F := by
  have h := he.second.change (neg_le_self he.positive.le)
  rw [integral_sub (dt_cont_int he.regular)
    ((applied_mem he.geom F).integrable (by norm_num)),
    applied_int (show r < R from he.geom.2.2.2).le] at h
  simp only [inward,zero_sub,sub_zero]
  linarith only [h]

theorem Line.arc (he : Line F u v (fun t => u t^3)) (i : Side) (hd : d ≤ R-r) :
    Arc d (face i R u) (inward i R v) := ⟨he.exterior i hd,he.face_start i⟩

theorem Wave.osc (he : Wave G I ν Q x y v w) (i : Side) (hd : d ≤ R-r) :
    Oscillation d ν (face i R Q) (face i R x) (face i R y) (inward i R v) (inward i R w) := by
  refine ⟨he.real.exterior i hd,he.imag.exterior i hd,he.real.face_start _,he.imag.face_start _,
    fun t ht => he.positive _ (i.mem ⟨ht.1,ht.2.trans ?_⟩)⟩
  exact hd.trans (sub_le_self R (show 0 < r from he.real.geom.2.2.1).le)

end HeatSelection.Cubic
