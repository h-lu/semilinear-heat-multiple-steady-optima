module

public import HeatProof.ReferencePrice

/-!
# Exact removal of the tracking cross term in §12
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


def Shape (y : H g) : H g := shape_lip.compLp shape_zero y

theorem Shape_ae (y : H g) : ∀ᵐ x ∂dx g, Shape y x = shape (y x) :=
  shape_lip.coeFn_compLp shape_zero y

theorem shape_cont : Continuous (Shape (g := g)) := shape_lip.continuous_compLp shape_zero

theorem drift_iff {y F : H g} :
    Drift (family g N ε β Λ) y F ↔ Dirichlet y (y + ε • Shape y - F) := by
  have hr : Reaction (family g N ε β Λ) y (y + ε • Shape y) := by
    filter_upwards [Shape_ae y,Lp.coeFn_add y (ε • Shape y),Lp.coeFn_smul ε (Shape y)]
      with x he ha hs
    rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,he]
    rfl
  constructor
  · rintro ⟨h,G,hh,hG,rfl⟩
    rw [hG.unique hr,sub_sub_cancel]
    exact hh
  · exact fun hd => ⟨_,_,hd,hr,(sub_sub_cancel _ _).symm⟩

/-- The shifted running cost Ψ with the same control and observation norms. -/
def psi (hN : Test (annulus g) N) (β Λ : ℝ) (y : H g) (u : U g) : ℝ :=
  ‖u‖^2/2 + β/2*‖observe g y‖^2 - Λ * ⟪bump hN,Shape y⟫_ℝ

variable (hN : Test (annulus g) N)
variable {y v : H g} {u : U g}

theorem running_lift (hp : Model (family g N ε β Λ)) (he : 0 < ε) (y : H g) (u : U g) :
    running (family g N ε β Λ) y u - running (family g N ε β Λ) 0 0 =
      ‖u‖^2/2 + β/2*‖observe g y‖^2 + Λ/ε*⟪bump hN - lapBump hN,y⟫_ℝ := by
  have hb : 0 < β := hp.2.1
  rw [hp.running_eq,hp.running_eq,map_zero,zero_sub,norm_neg,norm_zero,
    norm_sub_sq_real,real_inner_comm _ (observe g y),← liftObs_inner,
    lifting hN hp,real_inner_smul_left]
  simp only [family]
  field_simp
  ring

theorem shift (hp : Model (family g N ε β Λ)) (he : 0 < ε)
    (hd : Drift (family g N ε β Λ) y (inject hp.1 u - v)) :
    running (family g N ε β Λ) y u - running (family g N ε β Λ) 0 0 =
      psi hN β Λ y u - ⟪basePrice hN ε Λ,v⟫_ℝ := by
  have h := (bump_graph hN).symm_inner (drift_iff.mp hd)
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,inner_sub_right,
    real_inner_comm (inject hp.1 u),inject_inner,bump_input hN hp.1,inner_zero_right] at h
  rw [running_lift hN hp he,psi,basePrice,real_inner_smul_left,inner_sub_left,← h]
  field_simp
  ring

theorem steady_price (hp : Model (family g N ε β Λ)) (he : 0 < ε)
    (hs : Steady (family g N ε β Λ) y u) :
    running (family g N ε β Λ) y u - running (family g N ε β Λ) 0 0 =
      psi hN β Λ y u := by
  have hd := (steady_iff_drift hp.1).mp hs
  simpa only [inner_zero_right,sub_zero] using
    (shift hN hp he (v := 0) (y := y) (u := u) (by simpa only [sub_zero] using hd))

end HeatSelection.Switch
