module

public import HeatProof.ProbeBound

/-!
# Both endpoints and the real target on the observation set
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

def plus (R : ℝ) (u : ℝ → ℝ) (t : ℝ) := u (R-t)
def minus (R : ℝ) (u : ℝ → ℝ) (t : ℝ) := u (t-R)

def both (ψ : ℝ → ℝ) (n : ℕ) (R η : ℝ) (u : ℝ → ℝ) :=
  (probeAt ψ n η (plus R u)+probeAt ψ n η (minus R u))/2

def Kernels.low (κ : Kernels) (R η : ℝ) (u : ℝ → ℝ) :=
  20*both κ.fifth 5 R η u

def Kernels.eleventh (κ : Kernels) (R η : ℝ) (u : ℝ → ℝ) :=
  103950*both κ.high 11 R η u

def mirror (ψ : ℝ → ℝ) (n : ℕ) (R η x : ℝ) :=
  (ψ ((R-x)/η)+ψ ((R+x)/η))/(2*η^(n+1))

def Kernels.data (κ : Kernels) (R r β θ M η : ℝ) (ξ : Point) :=
  (θ * 20 * mirror κ.fifth 5 R η (axis.symm ξ) +
   M * 103950 * mirror κ.high 11 R η (axis.symm ξ))/(2*r*β)

def Kernels.problem (κ : Kernels) (R r β θ M η : ℝ) :=
  cubic (segment r R) β (κ.data R r β θ M η)

theorem Probe.smooth_mirror (hψ : Probe ψ) (n : ℕ) (R η : ℝ) :
    ContDiff ℝ ∞ (mirror ψ n R η) := by
  unfold mirror
  have := hψ.smooth
  fun_prop

theorem mirror_even (ψ : ℝ → ℝ) (n : ℕ) (R η x : ℝ) :
    mirror ψ n R η (-x) = mirror ψ n R η x := by
  rw [mirror,mirror,sub_neg_eq_add,← sub_eq_add_neg,add_comm (ψ _)]

theorem Probe.mirror_support (hψ : Probe ψ) (hr : 0 < r) (hη : 0 < η) (hd : 2*η < R-r) (n : ℕ)
    {x : ℝ} (hx : mirror ψ n R η x ≠ 0) : R-2*η ≤ |x| ∧ |x| ≤ R-η := by
  have h : (R-x)/η ∈ Ioo (1:ℝ) 2 ∨ (R+x)/η ∈ Ioo (1:ℝ) 2 := by
    by_contra! hn
    apply hx
    simp [mirror,hψ.vanish hn.1,hψ.vanish hn.2]
  rcases h with h|h
  · have h₁ := (lt_div_iff₀ hη).mp h.1
    have h₂ := (div_lt_iff₀ hη).mp h.2
    exact ⟨by linarith [le_abs_self x],abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have h₁ := (lt_div_iff₀ hη).mp h.1
  have h₂ := (div_lt_iff₀ hη).mp h.2
  exact ⟨by linarith [neg_le_abs x],abs_le.mpr ⟨by linarith,by linarith⟩⟩

end HeatSelection.Cubic
