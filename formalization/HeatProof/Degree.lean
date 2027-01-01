module

public import HeatProof.Hessian

/-!
# Finite dimensional polynomial spaces for solving the Poisson equation

Each step closes the preceding space under a single coordinate factor.
The Laplacian of the defining polynomial times an element stays in the
original space. No truncation of the input or state space will be made.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


/-- Real polynomials of total degree at most d, as actual functions. -/
def polys (g : Geometry) : ℕ → Submodule ℝ (Space g → ℝ)
  | 0 => Submodule.span ℝ {(1 : Space g → ℝ)}
  | d+1 => polys g d ⊔ ⨆ i : Fin g.n, (polys g d).map (LinearMap.mulLeft ℝ (coord i))

namespace polys

variable {d e : ℕ} {φ ψ : Space g → ℝ}

theorem fg (g : Geometry) (d : ℕ) : (polys g d).FG := by
  induction d with
  | zero => exact Submodule.fg_span_singleton _
  | succ d ih => exact ih.sup (Submodule.fg_iSup _ (fun i => ih.map _))

instance finite (g : Geometry) (d : ℕ) : FiniteDimensional ℝ (polys g d) :=
  Module.Finite.iff_fg.mpr (fg g d)

theorem lift (h : φ ∈ polys g d) : φ ∈ polys g (d+1) :=
  (le_sup_left : polys g d ≤ _ ⊔ ⨆ i : Fin g.n,
    (polys g d).map (LinearMap.mulLeft ℝ (coord i))) h

theorem mono (g : Geometry) : Monotone (polys g) :=
  monotone_nat_of_le_succ fun _ _ h => lift h

theorem coord_mul (h : φ ∈ polys g d) (i : Fin g.n) : coord i * φ ∈ polys g (d+1) := by
  rw [polys]
  apply le_sup_right (a := polys g d)
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_map.mpr ⟨φ,h,rfl⟩)

theorem const_mem (g : Geometry) (c : ℝ) (d : ℕ) : (fun _ : Space g => c) ∈ polys g d := by
  apply mono g (Nat.zero_le d)
  rw [polys,Submodule.mem_span_singleton]
  exact ⟨c,by ext; simp⟩

theorem zero_degree (h : φ ∈ polys g 0) : ∃ c, φ = (fun _ => c) := by
  rw [polys,Submodule.mem_span_singleton] at h
  obtain ⟨c,rfl⟩ := h
  exact ⟨c,by ext;simp⟩

theorem step {Q : (Space g → ℝ) → Prop} (h : φ ∈ polys g (d+1))
    (base : ∀ f ∈ polys g d, Q f)
    (mul : ∀ i, ∀ f ∈ polys g d, Q (coord i * f))
    (add : ∀ f f', Q f → Q f' → Q (f+f')) : Q φ := by
  rw [polys,Submodule.mem_sup] at h
  obtain ⟨f,hf,z,hz,rfl⟩ := h
  refine add _ _ (base f hf) (Submodule.iSup_induction (motive := Q) _ hz ?_ (base _ (Submodule.zero_mem _)) add)
  intro i y hy
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
  exact mul i x hx

theorem smooth (h : φ ∈ polys g d) : ContDiff ℝ ∞ φ := by
  induction d generalizing φ with
  | zero =>
    obtain ⟨c,rfl⟩ := zero_degree h
    exact contDiff_const
  | succ d ih =>
    exact step h (fun _ hf => ih hf) (fun i _ hf => (coord_smooth i).mul (ih hf))
      (fun _ _ u v => u.add v)

theorem mul_mem (h : φ ∈ polys g d) (k : ψ ∈ polys g e) : φ * ψ ∈ polys g (d+e) := by
  induction d generalizing φ with
  | zero =>
    obtain ⟨c,rfl⟩ := zero_degree h
    rw [zero_add]
    exact Submodule.smul_mem _ c k
  | succ d ih =>
    rw [Nat.succ_add]
    refine step (Q := fun f => f * ψ ∈ polys g (d+e+1)) h
      (fun _ hf => lift (ih hf)) (fun i f hf => ?_) (fun f f' hf hf' => ?_)
    · rw [mul_assoc]
      exact coord_mul (ih hf) i
    · rw [add_mul]
      exact Submodule.add_mem _ hf hf'

theorem partial_step (h : φ ∈ polys g (d+1)) (i : Fin g.n)
    (prev : ∀ f ∈ polys g d, partialAt i f ∈ polys g d ∧
      ∀ j, coord j * partialAt i f ∈ polys g d) : partialAt i φ ∈ polys g d := by
  refine (step (Q := fun f => ContDiff ℝ ∞ f ∧ partialAt i f ∈ polys g d) h
    (fun f hf => ⟨smooth hf,(prev f hf).1⟩) (fun j f hf => ?_) (fun _ _ h₁ h₂ => ?_)).2
  · refine ⟨(coord_smooth j).mul (smooth hf),?_⟩
    rw [partial_mul (coord_smooth j) (smooth hf),partial_coord]
    exact Submodule.add_mem _ ((prev f hf).2 j)
      (by rw [mul_comm]; exact Submodule.smul_mem _ (if j = i then (1:ℝ) else 0) hf)
  · exact ⟨h₁.1.add h₂.1,by rw [partial_add h₁.1 h₂.1];exact Submodule.add_mem _ h₁.2 h₂.2⟩

theorem partial_mem (h : φ ∈ polys g (d+1)) (i : Fin g.n) :
    partialAt i φ ∈ polys g d := by
  induction d generalizing φ with
  | zero =>
    apply partial_step h
    intro f hf
    obtain ⟨c,rfl⟩ := zero_degree hf
    simp [partial_const]
  | succ d ih =>
    exact partial_step h i fun f hf => ⟨lift (ih hf),fun j => coord_mul (ih hf) j⟩

theorem wall_mem (g : Geometry) : wall g ∈ polys g 2 := by
  have h : wall g = (fun _ => g.R^2) - ∑ i : Fin g.n, coord i * coord i := by
    ext x
    rw [wall,EuclideanSpace.real_norm_sq_eq]
    simp [coord,Finset.sum_apply,sq]
  rw [h]
  refine Submodule.sub_mem _ (const_mem _ _ _) (Submodule.sum_mem _ fun i _ => coord_mul ?_ i)
  simpa only [show (fun _ : Space g => (1:ℝ)) = 1 from rfl,mul_one] using
    coord_mul (const_mem g 1 0) i

theorem lap_wall_mem (h : φ ∈ polys g d) : lap (wall g * φ) ∈ polys g d := by
  have hm := mul_mem (wall_mem g) h
  rw [add_comm] at hm
  exact Submodule.sum_mem _ fun i _ => partial_mem (partial_mem hm i) i

end polys
end HeatSelection
