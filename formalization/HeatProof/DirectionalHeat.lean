module

public import HeatProof.SlidingFloor

/-!
# Comparison for heat equations on time intervals with one infinite endpoint
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace PrincipalHeat
variable {hg : Allowed g} {x y z : H g} {r t s T k : ℝ} {u v f : Path g}


variable {S : Set ℝ} {j : Path g} {C : ℝ}

def Forward (S : Set ℝ) (u f : Path g) :=
  ∀ ⦃s t⦄, Icc s t ⊆ S → s ≤ t → Response (t-s) (u s) (offset s f) (offset s u)

def Reverse (S : Set ℝ) (u f : Path g) :=
  ∀ ⦃s t⦄, Icc s t ⊆ S → s ≤ t → Response (t-s) (u t) (backwards t f) (backwards t u)

theorem Forward.sub (h : Forward S u f) (e : Forward S v j) :
    Forward S (u-v) (f-j) := fun _ _ hi ht => (h hi ht).sub (e hi ht)

theorem Reverse.sub (h : Reverse S u f) (e : Reverse S v j) :
    Reverse S (u-v) (f-j) := fun _ _ hi ht => (h hi ht).sub (e hi ht)

theorem Forward.neg (h : Forward S u f) :
    Forward S (-u) (-f) := fun _ _ hi ht => (h hi ht).neg

theorem Reverse.neg (h : Reverse S u f) :
    Reverse S (-u) (-f) := fun _ _ hi ht => (h hi ht).neg

theorem Forward.past (h : Forward S u f) (hg : Allowed g) (hs : Iic t ⊆ S)
    (hx : ∀ s ≤ t, ‖u s‖ ≤ C) (hf : ∀ s ≤ t, 0 ≤ f s) : 0 ≤ u t := by
  apply remote_nonneg hg C
  intro T ht
  have ha := sub_le_self t ht
  have he := h ((Icc_subset_Iic_self (a := t-T)).trans hs) ha
  rw [sub_sub_cancel] at he
  exact ⟨_,_,_,he,by simp [offset],hx _ ha,fun r hr =>
    hf _ (by linarith only [hr.2] : t-T+r ≤ t)⟩

theorem Reverse.future (h : Reverse S u f) (hg : Allowed g) (hs : Ici t ⊆ S)
    (hx : ∀ s ≥ t, ‖u s‖ ≤ C) (hf : ∀ s ≥ t, 0 ≤ f s) : 0 ≤ u t := by
  apply remote_nonneg hg C
  intro T ht
  have ha := le_add_of_nonneg_right (a := t) ht
  have he := h (Icc_subset_Ici_self.trans hs) ha
  rw [add_sub_cancel_left] at he
  exact ⟨_,_,_,he,by simp [backwards],hx _ ha,fun r hr =>
    hf _ (by linarith only [hr.2] : t ≤ t+T-r)⟩

theorem rest_forward (hx : Dirichlet x (x-y)) (c : ℝ) :
    Forward S (fun _ => c • x) (fun _ => c • y) :=
  fun _ _ _ ht => resting (sub_nonneg.mpr ht) hx c

theorem rest_reverse (hx : Dirichlet x (x-y)) (c : ℝ) :
    Reverse S (fun _ => c • x) (fun _ => c • y) :=
  fun _ _ _ ht => resting (sub_nonneg.mpr ht) hx c

theorem Forward.floor (h : Forward S u f) (hg : Allowed g) (hs : Iic t ⊆ S)
    (hx : ∀ s ≤ t, ‖u s‖ ≤ C) (hy : Dirichlet x (x-y)) (c : ℝ)
    (hf : ∀ s ≤ t, c • y ≤ f s) : c • x ≤ u t :=
  sub_nonneg.mp ((h.sub (rest_forward hy c)).past hg hs (C := C+‖c • x‖)
    (fun r hr => (norm_sub_le _ _).trans (add_le_add (hx r hr) le_rfl))
    (fun r hr => sub_nonneg.mpr (hf r hr)))

theorem Reverse.floor (h : Reverse S u f) (hg : Allowed g) (hs : Ici t ⊆ S)
    (hx : ∀ s ≥ t, ‖u s‖ ≤ C) (hy : Dirichlet x (x-y)) (c : ℝ)
    (hf : ∀ s ≥ t, c • y ≤ f s) : c • x ≤ u t :=
  sub_nonneg.mp ((h.sub (rest_reverse hy c)).future hg hs (C := C+‖c • x‖)
    (fun r hr => (norm_sub_le _ _).trans (add_le_add (hx r hr) le_rfl))
    (fun r hr => sub_nonneg.mpr (hf r hr)))

end PrincipalHeat
end HeatSelection.Switch
