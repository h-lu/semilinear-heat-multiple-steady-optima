module

public import HeatProof.ClosedCompact

/-!
# A bounded linear periodic heat solver on continuous pair paths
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

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}


abbrev Window (g : Geometry) (t : ℝ) := C(Icc 0 t,E g)

namespace Window

def wrap (X : ℝ → E g) (h : ContinuousOn X (Icc 0 t)) : Window g t := ⟨_,h.domRestrict⟩
def lift (ht : 0 < t) (u : Window g t) : ℝ → E g := IccExtend ht.le u

variable {hg : Allowed g} {ht : 0 < t} {u v : Window g t}

theorem lift_cont (ht : 0 < t) (u : Window g t) : Continuous (lift ht u) :=
  u.continuous.comp continuous_projIcc

theorem at_time (u : Window g t) (ht : 0 < t) {r : ℝ} (hr : r ∈ Icc 0 t) :
    lift ht u r = u ⟨r,hr⟩ := IccExtend_of_mem ht.le u hr

theorem lift_bound (ht : 0 < t) (u : Window g t) (r : ℝ) : ‖lift ht u r‖ ≤ ‖u‖ :=
  u.norm_coe_le_norm _

theorem lift_wrap (ht : 0 < t) (hx : ContinuousOn X (Icc 0 t)) :
    EqOn (lift ht (wrap X hx)) X (Icc 0 t) :=
  fun _ hr => at_time _ ht hr

theorem lift_inj (ht : 0 < t) (h : EqOn (lift ht u) (lift ht v) (Icc 0 t)) : u = v := by
  ext1 r
  exact (at_time _ ht r.property).symm.trans ((h r.property).trans (at_time _ ht r.property))

theorem exists_closed (hg : Allowed g) (ht : 0 < t) (u : Window g t) :
    ∃ x : Window g t, ClosedArc 0 t (lift ht x) (lift ht u) := by
  obtain ⟨X,hX,hp⟩ := diagonal_exists hg ht (lift_cont ht u).continuousOn
  have he := lift_wrap ht hX.cont
  exact ⟨wrap X hX.cont,hX.congr he (fun _ _ => rfl),
    (he (right_mem_Icc.mpr ht.le)).trans (hp.trans (he (left_mem_Icc.mpr ht.le)).symm)⟩

theorem unique (hg : Allowed g) (ht : 0 < t) (h : ClosedArc 0 t (lift ht u) f)
    (k : ClosedArc 0 t (lift ht v) X) (he : EqOn f X (Icc 0 t)) :
    u = v := lift_inj ht (h.diagonal_unique k hg ht he)

def response (hg : Allowed g) (ht : 0 < t) : Window g t →ₗ[ℝ] Window g t where
  toFun u := (exists_closed hg ht u).choose
  map_add' u v := by
    apply lift_inj ht
    exact ClosedArc.diagonal_unique (exists_closed hg ht (u+v)).choose_spec
      ((exists_closed hg ht u).choose_spec.add (exists_closed hg ht v).choose_spec) hg ht (fun _ _ => rfl)
  map_smul' r u := by
    apply lift_inj ht
    exact ClosedArc.diagonal_unique (exists_closed hg ht (r • u)).choose_spec
      ((exists_closed hg ht u).choose_spec.smul r) hg ht (fun _ _ => rfl)

theorem response_closed (hg : Allowed g) (ht : 0 < t) (u : Window g t) :
    ClosedArc 0 t (lift ht (response hg ht u)) (lift ht u) :=
  (exists_closed hg ht u).choose_spec

def solver (hg : Allowed g) (ht : 0 < t) : Window g t →L[ℝ] Window g t :=
  (response hg ht).mkContinuous (gap g)⁻¹ fun u => by
    rw [inv_mul_eq_div]
    apply (ContinuousMap.norm_le _ (div_nonneg (norm_nonneg _) (gap_pos hg).le)).mpr
    intro r
    have hn := (response_closed hg ht u).diagonal_bound hg ht (norm_nonneg u)
      (fun s _ => lift_bound _ _ s) r r.property
    rwa [at_time _ _ r.property] at hn

theorem solve_closed (hg : Allowed g) (ht : 0 < t) (u : Window g t) :
    ClosedArc 0 t (lift ht (solver hg ht u)) (lift ht u) :=
  response_closed hg ht u

end Window

end Spectral
end HeatSelection.Switch
