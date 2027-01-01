module

public import HeatProof.LegDirection

/-!
Norm attainment for the screened heat inverse on nonnegative data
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


def images (hg : Allowed g) :=
  {t : ℝ | ∃ x, Positive x ∧ ‖x‖ ≤ 1 ∧ ‖greenMap hg x‖ = t}

theorem top_bound (hg : Allowed g) : BddAbove (images hg) := by
  refine ⟨1,?_⟩
  rintro t ⟨x,_,h,rfl⟩
  exact (green_norm hg x).trans h

def radius (hg : Allowed g) := sSup (images hg)

theorem unit_bound (hg : Allowed g) (hx : Positive x) (hn : ‖x‖ ≤ 1) :
    ‖greenMap hg x‖ ≤ radius hg := le_csSup (top_bound hg) ⟨_,hx,hn,rfl⟩

theorem bound (hg : Allowed g) (hx : Positive x) : ‖greenMap hg x‖ ≤ radius hg * ‖x‖ := by
  by_cases hz : x = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  have hp : Positive (‖x‖⁻¹ • x) := by
    filter_upwards [hx,Lp.coeFn_smul ‖x‖⁻¹ x] with ξ hh hs
    rw [hs,Pi.smul_apply,smul_eq_mul]
    positivity
  have he := unit_bound hg hp (by rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne'])
  rwa [map_smul,norm_smul_of_nonneg (by positivity),inv_mul_le_iff₀ hn,mul_comm] at he

theorem radius_pos (hg : Allowed g) : 0 < radius hg := by
  obtain ⟨u,hu,hp⟩ := positive_input hg
  have hi := (inject hg).injective
  have he : inject hg u ≠ 0 := fun h => hu (hi (h.trans (map_zero _).symm))
  have hx := magnitude_pos (inject hg u)
  have hn : magnitude (inject hg u) ≠ 0 :=
    norm_ne_zero_iff.mp ((magnitude_norm _).trans_ne (norm_ne_zero_iff.mpr he))
  exact pos_of_mul_pos_left ((norm_pos_iff.mpr (fun h => hn (green_inj hg
    (h.trans (map_zero _).symm)))).trans_le (bound hg hx)) (norm_nonneg _)

theorem top (hg : Allowed g) :
    ∃ x, Positive x ∧ ‖x‖ ≤ 1 ∧ ‖greenMap hg x‖ = radius hg := by
  obtain ⟨r,_,hr,he⟩ := exists_seq_tendsto_sSup
    (show (images hg).Nonempty from ⟨_,0,Positive.zero _,by simp,rfl⟩) (top_bound hg)
  choose X hp hu hm using he
  obtain ⟨x,σ,hσ,hx⟩ := weak_subseq hu
  obtain ⟨y,τ,hτ,hy⟩ := dirichlet_subseq hg (R := 1+1) (fun n => green_graph hg (X (σ n)))
    (fun n => (norm_sub_le _ _).trans (add_le_add ((green_norm hg _).trans (hu _)) (hu _)))
  have hw := hx.subseq hτ
  have hpos : Positive x := hw.ae_mem (s := fun _ => Ici 0) (fun _ => convex_Ici _)
    (fun _ => isClosed_Ici) (Eventually.of_forall fun _ => hp _)
  refine ⟨x,hpos,hx.norm_le (Eventually.of_forall fun _ => hu _),?_⟩
  have ht : y = greenMap hg x := (weak_of_strong hy).unique (hw.map (greenMap hg))
  rw [← ht]
  exact tendsto_nhds_unique hy.norm ((hr.comp (hσ.comp hτ).tendsto_atTop).congr'
    (Eventually.of_forall fun n => (hm _).symm))

end PrincipalHeat
end HeatSelection.Switch
