module

public import HeatProof.ReducedEnergy

/-!
# The symplectic factor in the two central coordinates
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral Local
namespace Datum.Params
variable {D : Datum g} (p : Params D) {a δ : ℝ} {d : Decay D} {X Y : E g}


def horizontal : Spectral.Phase := (1,0)
def vertical : Spectral.Phase := (0,1)

@[simp] theorem horizontal_norm : ‖horizontal‖ = 1 := by
  rw [Prod.norm_def,horizontal,norm_one,norm_zero,max_eq_left zero_le_one]

@[simp] theorem vertical_norm : ‖vertical‖ = 1 := by
  rw [Prod.norm_def,vertical,norm_one,norm_zero,max_eq_right zero_le_one]

theorem phase_expand (x : Spectral.Phase) : x = x.1 • horizontal+x.2 • vertical := by
  simp [horizontal,vertical]

theorem symp_plane (T : Spectral.Phase →L[ℝ] E g) (x y : Spectral.Phase) :
    symp (T x) (T y) = symp (T horizontal) (T vertical)*(x.1*y.2-x.2*y.1) := by
  conv => lhs; rw [phase_expand x,phase_expand y]
  simp only [map_add,map_smul,add_symp,smul_symp,symp_add,symp_smul,symp_self,
    symp_skew (T vertical) (T horizontal)]
  ring

namespace Valid
variable {p} (h : p.Valid d a δ) {x y u v : Spectral.Phase}

def area (x : Spectral.Phase) :=
  symp (h.jet.tangent x horizontal) (h.jet.tangent x vertical)

theorem gradient_area (x u : Spectral.Phase) :
    h.gradient x u = h.area x*((h.sheet.reduced x).1*u.2-(h.sheet.reduced x).2*u.1) :=
  symp_plane (h.jet.tangent x) _ _

theorem energy_constant {X : ℝ → E g} (he : h.sheet.Entire X) {t : ℝ}
    (hi : h.inside (coords D (X t))) :
    HasDerivAt (fun s => h.energy (coords D (X s))) 0 t := by
  have hh := (h.derivative hi).comp_hasDerivAt t (h.sheet.evolves he t)
  rw [h.gradient_area,mul_comm (h.sheet.reduced _).1,sub_self,mul_zero] at hh
  exact hh

theorem area_cont : Continuous h.area :=
  symp_cont.comp ((h.jet.tangent_cont.clm_apply continuous_const).prodMk
    (h.jet.tangent_cont.clm_apply continuous_const))

theorem projection (x : Spectral.Phase) :
    h.area x = D.inertia +
      symp (D.fast (h.jet.tangent x horizontal)) (D.fast (h.jet.tangent x vertical)) := by
  let T := h.jet.tangent x
  have h₁ : D.posCoord (T horizontal) = 1 :=
    congrArg Prod.fst (h.jet.tangent_project x horizontal)
  have h₂ : D.velCoord (T vertical) = 1 :=
    congrArg Prod.snd (h.jet.tangent_project x vertical)
  have ht : symp (T horizontal) D.conjugate = D.inertia := by
    rw [D.pos_eq,div_eq_iff D.inertia_pos.ne',one_mul] at h₁
    exact h₁
  have hu : symp D.axisPair (T vertical) = D.inertia := by
    rw [D.vel_eq,div_eq_iff D.inertia_pos.ne',one_mul] at h₂
    exact h₂
  have hm : ∀ u, D.center (T u) = embed D u := fun u => by
    rw [← embed_coords,show coords D (T u) = u from h.jet.tangent_project _ _]
  have hp : embed D horizontal = D.axisPair := by simp [embed_eq,plane,horizontal]
  have hv : embed D vertical = D.conjugate := by simp [embed_eq,plane,vertical]
  change symp (T horizontal) (T vertical) =
    D.inertia+symp (D.fast (T horizontal)) (D.fast (T vertical))
  rw [D.fast_eq,D.fast_eq,hm,hm,hp,hv,sub_symp,symp_sub,symp_sub,ht,hu,D.axis_conjugate]
  ring

theorem area_bound (x : Spectral.Phase) :
    |h.area x-D.inertia| ≤ 2*(Sheet.slopeFactor d δ*p.L a)^2 := by
  rw [h.projection,add_sub_cancel_left]
  apply (symp_norm _ _).trans
  have hh := h.jet.tangent_fast x horizontal
  have hv := h.jet.tangent_fast x vertical
  rw [horizontal_norm,mul_one] at hh
  rw [vertical_norm,mul_one] at hv
  rw [mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hh hv (norm_nonneg _)
    ((norm_nonneg _).trans hh)) two_pos.le

end Valid

end Datum.Params
end HeatSelection.Switch
