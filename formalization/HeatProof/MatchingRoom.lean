module

public import HeatProof.MatchingTime

/-!
# Space for short translations inside the domain of the physical Hamiltonian
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

variable {τ L U K T M R : ℝ} {X Y : ℝ → E g} {z : ℝ → Spectral.Phase}


theorem Strip.room {h : Patch m w d a δ} (i : h.Strip τ L U X) (ht : t ∈ Icc L U) :
    ‖h.spine X L U t‖+innerSize b d δ a τ ≤ h.extent := by
  have hp := i.size
  have hc := Sheet.tracking_pos d i.pos
  let R := innerSize b d δ a τ
  have he := (i.close ht).trans (mul_le_of_le_one_right (mul_pos hc hp).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr i.pos.le) (clearance_nn ht))))
  have hx := norm_le_norm_sub_add (h.restore (h.spine X L U t)) (X t)
  rw [norm_sub_rev] at hx
  have hu : R*(1+3*‖coords D‖*(1+Sheet.trackingFactor d τ)) ≤ h.extent :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hh : ‖h.restore (h.spine X L U t)‖ ≤ (1+Sheet.trackingFactor d τ)*R := by
    unfold R;linarith only [hx,he,i.bound _ ht]
  have hj := h.project_bound (h.restore (h.spine X L U t))
  rw [h.project_restore] at hj
  change _ + R ≤ _
  linarith only [hu,hj,mul_le_mul_of_nonneg_left hh (show 0 ≤ 3*‖coords D‖ by positivity)]

namespace Gentle
variable {h} {η c : ℝ} (u : h.Gentle η)
include u

theorem dynamics_lip (x y : Spectral.Phase) :
    ‖h.dynamics x-h.dynamics y‖ ≤ 2*‖x-y‖ := by
  have hh := (norm_le_norm_sub_add _ _).trans (add_le_add_left (u.difference x y) _)
  have hn : ‖nilpotent (x-y)‖ ≤ ‖x-y‖ := by
    rw [phase_nil,Prod.norm_def ((x-y).2,(0:ℝ)),norm_zero,max_eq_left (norm_nonneg _)]
    exact norm_snd_le (x-y)
  linarith only [hh,hn,mul_le_mul_of_nonneg_right u.small (norm_nonneg (x-y)),norm_nonneg (x-y)]

theorem dynamics_le (x : Spectral.Phase) : ‖h.dynamics x‖ ≤ 2*‖x‖ := by
  have he := u.dynamics_lip x (w.location false,0)
  rw [h.equilibrium,sub_zero] at he
  simpa [Well.location,Prod.mk_zero_zero] using he

theorem speed_lower (hx : 2*c ≤ |(h.dynamics x).1|) (hy : ‖y-x‖ ≤ c/2) :
    c ≤ |(h.dynamics y).1| := by
  have hh := (norm_fst_le _).trans (u.dynamics_lip x y)
  rw [Prod.fst_sub,Real.norm_eq_abs,norm_sub_rev x y] at hh
  linarith only [hx,hy,(abs_sub_abs_le_abs_sub _ _).trans hh]

theorem energy_match (hx : 2*c ≤ |(h.dynamics x).1|) (hc : 0 < c)
    (hy : ‖(q,v)-x‖ ≤ c/2) (hz : ‖(q,s)-x‖ ≤ c/2)
    (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent) (hs : |s| ≤ h.extent) :
    D.inertia/4*c*‖(q,v)-(q,s)‖ ≤ |h.energy (q,v)-h.energy (q,s)| := by
  simp only [Prod.norm_def ((q,v)-(q,s)),Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_right (abs_nonneg (v-s)),Real.norm_eq_abs]
  apply displacement_abs (f := fun r => h.energy (q,r))
    (f' := fun r => h.density (q,r)*(h.dynamics (q,r)).1)
    (fun _ hr => h.energy_v hq (abs_between hs hv hr))
  intro r hr
  rw [abs_mul,abs_of_pos (h.density_pos _)]
  have hl : |r-x.2| ≤ c/2 := by
    have hj := (norm_snd_le _).trans hy
    have hk := (norm_snd_le _).trans hz
    simp only [Prod.snd_sub,Real.norm_eq_abs] at hj hk
    rw [abs_le] at hj hk ⊢
    have he := uIcc_subset_Icc (a₂ := x.2-c/2) (b₂ := x.2+c/2)
      (by constructor <;> linarith only [hk] : s ∈ Icc _ _)
      (by constructor <;> linarith only [hj] : v ∈ Icc _ _) hr
    constructor <;> linarith only [he.1,he.2]
  exact mul_le_mul (h.density_range _).1
    (u.speed_lower hx (max_le ((norm_fst_le ((q,v)-x)).trans hy) hl)) hc.le (h.density_pos _).le

end Gentle

end Datum.Bounds.Patch
end HeatSelection.Switch
