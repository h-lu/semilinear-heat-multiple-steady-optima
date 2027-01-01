module

public import HeatProof.PhasePairing

/-!
# The limiting Hamiltonian and its zero eigendirection
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {X Y Z F : E g} {hg : Allowed g} {r t : ℝ}


theorem first_eq {Q M : Op g} (h : Graph (blocks hg Q M) X Y) :
    Dirichlet X.1 (Q X.1 + Y.1 - inside hg X.2) := by
  have he := h.1
  rw [blocks_apply] at he
  convert he using 1
  dsimp
  abel

theorem second_eq {Q M : Op g} (h : Graph (blocks hg Q M) X Y) :
    Dirichlet X.2 (M X.1+Q X.2-Y.2) := h.2

theorem energy {Q M : Op g} (hq : Diagonal Q) (h : Graph (blocks hg Q M) X Y) :
    ‖cut (du_le_dx hg) X.2‖^2 + ⟪X.1,M X.1⟫_ℝ =
      ⟪X.1,Y.2⟫_ℝ + ⟪X.2,Y.1⟫_ℝ := by
  have he := (first_eq h).symm_inner (second_eq h)
  rw [inner_sub_right,inner_add_right,inner_sub_left,inner_add_left,hq.symm,
    real_inner_comm X.2 Y.1,real_inner_comm X.2 (inside hg X.2),inside_inner] at he
  linarith only [he]

end Spectral
open Spectral

namespace Datum
variable (D : Datum g) {X Y : E g}

def ref : Mat g := blocks D.hg (ContinuousLinearMap.id ℝ (H g)) (-(D.threshold • D.mulN))

def axisPair : E g := (D.Y,D.P)

theorem ref_sym : Symplectic D.ref := by
  apply symmetric D.hg (Diagonal.id _)
  rw [← neg_one_smul ℝ (D.threshold • D.mulN)]
  exact (show Diagonal D.mulN from ⟨_,D.mulN_ae⟩).smul _ |>.smul _

theorem axis_graph : Graph D.ref D.axisPair 0 := by
  change Dirichlet D.Y (0-(inside D.hg D.P-D.Y)) ∧
    Dirichlet D.P (-(D.threshold • D.mulN D.Y)+D.P-0)
  have he : inside D.hg D.P = inject D.hg D.first :=
    congrArg (inject D.hg) D.P_control
  rw [he,zero_sub,neg_sub,sub_zero,neg_add_eq_sub]
  exact ⟨D.Y_graph,D.P_graph⟩

theorem Y_ne : D.Y ≠ 0 := by
  obtain ⟨b⟩ := D.bounds
  exact b.ground.ne

theorem axis_ne : D.axisPair ≠ 0 := fun h => D.Y_ne (congrArg Prod.fst h)

variable {D}

theorem reference_kernel (h : Graph D.ref X 0) : ∃ c : ℝ, X = c • D.axisPair := by
  let u := cut (du_le_dx D.hg) X.2
  have hx : transfer D.hg u = X.1 := by
    apply (green_iff D.hg).mpr
    have hh := first_eq h
    rw [ContinuousLinearMap.id_apply,Prod.fst_zero,add_zero] at hh
    exact hh
  have he := energy (Diagonal.id _) h
  simp only [neg_apply,smul_apply,inner_neg_right,real_inner_smul_right,Prod.snd_zero,Prod.fst_zero,
    inner_zero_right] at he
  have hu : D.threshold * D.moment (transfer D.hg u) = ‖u‖^2 := by
    rw [hx,moment]; unfold u; linarith only [he]
  have ha := congrArg (transfer D.hg) (D.axis hu)
  rw [hx,map_smul] at ha
  refine ⟨⟪u,D.first⟫_ℝ,Prod.ext ha ?_⟩
  have hp := second_eq h
  simp only [ContinuousLinearMap.id_apply,Prod.snd_zero,sub_zero,neg_apply,smul_apply,
    neg_add_eq_sub] at hp
  have hh := (green_iff D.hg).mpr hp
  rw [ha,map_smul D.mulN,smul_comm D.threshold,map_smul] at hh
  exact hh.symm

end Datum
end HeatSelection.Switch
