module

public import HeatProof.OpenStrip

/-!
# A pair of simple real poles and a common wider strip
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

namespace Datum
variable (D : Datum g) {X Y Z F : E g} {V : Mat g} {r s t : ℝ}


variable {D} {P : Problem g} {a p : H g} {J : Linearized P a p}

theorem Root.nearest (h : D.Root (frame D.hg J) r) (hp : SteadyAdjoint P a p)
    (hv : dist (frame D.hg J) D.ref ≤ D.width)
    (hf : dist (D.slopeVector (frame D.hg J) (-r) r) D.conjugate ≤ D.width)
    (hr : r < D.width) : Nearest P a r := by
  refine ⟨h.pos,p,hp,h.poles.1,h.poles.2,D.width,hr,?_⟩
  intro z hz h₁ h₂
  exact regular D.hg J (fun _ _ he => h.away (D.clear hv hf hz) h₁ h₂ he)

theorem scalar_gt (D : Datum g) {u : U g} (ht : Triple P a u p) (hp : Model P)
    (J : Linearized P a p) (hs : StrictFrequency P a)
    (hv : D.OK (frame D.hg J) 0) (hl : 0 < D.read (D.branch (frame D.hg J) 0)) :
    0 < D.scalar (frame D.hg J) 0 := by
  let V := frame D.hg J
  let W := D.branch V 0
  let i := cut (du_le_dx D.hg) W.2
  have hh : Graph (blocks D.hg J.Q J.M) W (D.scalar V 0 • D.marker) := by
    simpa only [V,W,frame,zero_smul,add_zero] using hv.branch_graph
  have hf := first_eq hh
  rw [Prod.smul_fst,marker,smul_zero,add_zero] at hf
  have hu : Harmonic J 0 (inject D.hg i) (inject D.hg 0) W.1 0 := by
    rw [Harmonic,zero_smul,zero_smul,sub_zero,map_zero,map_zero,add_zero,sub_zero]
    exact ⟨hf,Dirichlet.zero g⟩
  have he : i ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hu
    have hq := (hu.eq_zero hp).1
    change 0 < D.read W at hl
    rw [D.read_eq,symp,hq,marker] at hl
    simp at hl
  obtain ⟨c,hc,h⟩ := (ht.freq_iff J hp).mp hs
  have hhi := h hu
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,inner_zero_left,add_zero] at hhi
  have hi := energy (show Diagonal J.Q from ⟨_,J.potential⟩) hh
  rw [Prod.smul_snd,Prod.smul_fst,real_inner_smul_right,real_inner_smul_right,marker] at hi
  have heq : ‖i‖^2 + ⟪W.1,J.M W.1⟫_ℝ = D.scalar V 0 * D.read W := by
    rw [D.read_eq,symp,marker]
    simpa only [inner_zero_right,sub_zero,mul_zero,add_zero,i] using hi
  exact pos_of_mul_pos_left
    (heq ▸ (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr he))).trans_le hhi :
      0 < D.scalar V 0 * D.read W) hl.le

end Datum
end HeatSelection.Switch
