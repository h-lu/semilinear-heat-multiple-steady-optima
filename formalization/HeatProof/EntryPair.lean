module

public import HeatProof.ExitEnergy

/-!
# Normalization at the initial cut of two actual finite solutions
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

variable {θ A B : ℝ}

open PrincipalHeat
variable {p : Mode g} {c e : ℝ}


structure Entry (h : Patch m w d a δ) (K L τ θ s R : ℝ)
    (X Y : ℝ → E g) (x y : Spectral.Phase) : Prop where
  pos : 0 ≤ L
  length : 0 ≤ s
  pair : h.Together τ θ s (fun t => X (L+t)) (fun t => Y (L+t)) x y R
  variation : ∀ z : ℝ, ∃ F, Variation D K w.ε (Icc 0 (L+s)) (fun t => z • (X t-Y t)) F

theorem entry_of_shots (i : w.Shot K T X) (j : w.Shot K U Y) (hw : w.Slim)
    (hl : 0 ≤ L) (hs : 0 ≤ s) (ht : L+s ≤ T) (hu : L+s ≤ U)
    (hk : h.Together τ θ s (fun t => X (L+t)) (fun t => Y (L+t)) x y R) :
    h.Entry K L τ θ s R X Y x y := by
  refine ⟨hl,hs,hk,fun z => ?_⟩
  simpa only [zero_add] using i.variation j hw (S := Icc 0 (L+s)) (a := 0) (b := 0)
    (fun _ hr => by rw [zero_add];exact Icc_subset_Icc_right ht hr)
    (fun _ hr => by rw [zero_add];exact Icc_subset_Icc_right hu hr) z

def EntryBound (L : ℝ) (X Y : ℝ → E g) (x y : Spectral.Phase) (M : ℝ) :=
  (∀ r ∈ Icc 0 L, ‖X r-Y r‖ ≤ M) ∧ ‖x-y‖ ≤ M

theorem EntryBound.mono (he : EntryBound L X Y x y A) (ha : A ≤ B) :
    EntryBound L X Y x y B :=
  ⟨fun _ hr => (he.1 _ hr).trans ha,he.2.trans ha⟩

namespace Entry
variable {h} (i : h.Entry K L τ θ s R X Y x y)
include i

theorem maximum :
    ∃ M, EntryBound L X Y x y M ∧ ((∃ r ∈ Icc 0 L, ‖X r-Y r‖ = M) ∨ ‖x-y‖ = M) := by
  obtain ⟨F,hf⟩ := i.variation 1
  have hc := hf.cont.mono (show Icc 0 L ⊆ Icc 0 (L+s) from
    Icc_subset_Icc_right (le_add_of_nonneg_right i.length))
  simp only [one_smul] at hc
  obtain ⟨t,ht,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr i.pos) hc.norm
  refine ⟨max ‖X t-Y t‖ ‖x-y‖,⟨fun r hr => (hh hr).trans (le_max_left _ _),le_max_right _ _⟩,?_⟩
  rcases le_total ‖X t-Y t‖ ‖x-y‖ with he|he
  · exact .inr (max_eq_right he).symm
  exact .inl ⟨t,ht,(max_eq_left he).symm⟩

def sample (hb : EntryBound L X Y x y M) (hm : R < M) : Sample m d a δ τ θ :=
  let hp := i.pair.nonneg.trans_lt hm
  ⟨w,h,_,_,x,y,s,R,i.pair,M⁻¹,inv_pos.mpr hp,
    (inv_mul_le_one₀ hp).mpr (by simpa using hb.1 _ (right_mem_Icc.mpr i.pos)),
    (inv_mul_le_one₀ hp).mpr hb.2,(inv_mul_le_one₀ hp).mpr hm.le⟩

theorem sample_start (hb : EntryBound L X Y x y M) (hm : R < M) (t : ℝ) :
    (i.sample hb hm).start L t = M⁻¹ • (X t-Y t) := by simp [Sample.start,Sample.J,sample]

theorem starts (hb : EntryBound L X Y x y M) (hm : R < M)
    (hn : (∃ r ∈ Icc 0 L, ‖X r-Y r‖ = M) ∨ ‖x-y‖ = M) :
    (i.sample hb hm).Starts K L := by
  have hp := i.pair.nonneg.trans_lt hm
  have he := funext (i.sample_start hb hm)
  refine ⟨?_,?_,?_⟩
  · rw [he];exact i.variation _
  · intro r hr
    rw [i.sample_start,norm_smul_of_nonneg (inv_pos.mpr hp).le]
    exact (inv_mul_le_one₀ hp).mpr (hb.1 _ hr)
  rcases hn with ⟨r,hr,hn⟩|hn
  · exact .inl ⟨r,hr,by rw [i.sample_start,norm_smul_of_nonneg (inv_pos.mpr hp).le,hn,
      inv_mul_cancel₀ hp.ne']⟩
  right
  rw [Sample.Z_zero]
  change ‖M⁻¹ • (x-y)‖ = 1
  rw [norm_smul_of_nonneg (inv_pos.mpr hp).le,hn,inv_mul_cancel₀ hp.ne']

end Entry

end Datum.Bounds.Patch
end HeatSelection.Switch
