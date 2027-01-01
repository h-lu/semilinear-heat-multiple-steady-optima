module

public import HeatProof.WellEnergy

/-!
# A lower bound for every trajectory staying in the optimal steady set
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

theorem drift_running (hp : Model P) {p q : U g} (he : running P x q = m P) {w : H g}
    (hw : w = inject hp.geometry p - inject hp.geometry q) :
    m P + ⟪inject hp.geometry q,w⟫_ℝ ≤ running P x p := by
  have h := sq_nonneg ‖inject hp.geometry p - inject hp.geometry q‖
  rw [norm_sub_sq_real,real_inner_comm,LinearIsometry.norm_map,LinearIsometry.norm_map] at h
  rw [← he,hp.running_eq,hp.running_eq,hw,inner_sub_right,real_inner_self_eq_norm_sq,
    LinearIsometry.norm_map]
  linarith only [h]

theorem Heat.static_arc (hy : Heat P T x u y) (hp : Model P) (hs : 0 < s) (ht : s < T)
    (hm : MapsTo y (Icc s T) (wells P)) :
    (T-s)*m P + (spatialEnergy P (y T) - spatialEnergy P (y s)) ≤ action P u y s T := by
  obtain ⟨w,hw,_,hW⟩ := (hy.balance hp.geometry hs ht le_rfl).drift
  obtain ⟨hc,hd⟩ := hw.well_chain hp ht.le hm
  have hi := (dt_integrable_iff ht.le).mpr hc.intervalIntegrable_deriv
  have h := integral_mono_ae ((integrable_const (m P)).add hi)
    ((hy.running_integrable hp).mono_measure (dt_mono hs.le (le_refl T))) (by
      filter_upwards [hd,hW,dt_ae_closed s T] with r hdr hw' hr
      obtain ⟨b,hb,he,_⟩ := hp.well_drift (hm hr)
      rw [Pi.add_apply,hdr _ hb]
      exact drift_running hp he (by rw [hb.unique hw',force,sub_sub_cancel]))
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const (m P)) hi,integral_const,dt_univ ht.le,
    smul_eq_mul,dt_integral ht.le,hc.integral_deriv_eq_sub] at h
  exact h

theorem Model.static_obstruction (hp : Model P) (hl : rho P < m P) (M : ℝ) :
    ∃ L : ℝ, 1 < L ∧ ∀ {x : H g} {u : Input g} {y : Path g},
      Heat P L x u y → MapsTo y (Icc 0 L) (wells P) → M < excess P L u y := by
  obtain ⟨C,hC⟩ := hp.wells_compact.exists_bound_of_continuousOn hp.well_energy_lip.continuousOn
  obtain ⟨L,hL⟩ := exists_gt (max 1 ((M+m P+2*C)/(m P-rho P)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hL
  refine ⟨L,h₁,fun {x u y} hy hm => ?_⟩
  have hi := hy.static_arc hp one_pos h₁ (hm.mono_left (Icc_subset_Icc zero_le_one le_rfl))
  have h0 : 0 ≤ action P u y 0 1 := integral_nonneg fun _ => hp.running_nonneg _ _
  have ha := hy.action_add hp le_rfl zero_le_one h₁.le le_rfl
  have hj := hC _ (hm (show (1:ℝ) ∈ Icc 0 L from ⟨zero_le_one,h₁.le⟩))
  have hk := hC _ (hm (right_mem_Icc.mpr (zero_le_one.trans h₁.le)))
  rw [Real.norm_eq_abs] at hj hk
  change M < action P u y 0 L - rho P * L
  linarith only [hi,h0,ha,(abs_le.mp hj).2,(abs_le.mp hk).1,
    (div_lt_iff₀ (sub_pos.mpr hl)).mp h₂]

theorem Heat.prefix_bound (hy : Heat P T x u y) (hp : Model P) (ht : t ∈ Icc 0 T)
    (he : cost P T u y - value P T x ≤ E) :
    excess P t u y ≤ E + reduced P T x - reduced P (T-t) (y t) := by
  have h : cost P t u y + action P u y t T = cost P T u y :=
    hy.action_add hp le_rfl ht.1 ht.2 le_rfl
  unfold excess reduced
  linarith only [hy.suffix_value hp ht,he,h]

theorem Model.portion_bound (hp : Model P) (R E : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g}, ‖x‖ ≤ R → Heat P T x u y →
        cost P T u y - value P T x ≤ E →
        ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
          action P u y a b - rho P*(b-a) ≤ M := by
  obtain ⟨S,_,_,hS⟩ := hp.bounded_states R E
  obtain ⟨A,_,hA⟩ := hp.reduced_bound R
  obtain ⟨B,_,hB⟩ := hp.reduced_bound S
  refine ⟨max 0 (E+2*A+B),le_max_left _ _,?_⟩
  intro T x u y hx hy he a b ha hab hb
  have h₁ := (abs_le.mp (hA hy.1 hx)).2
  have h₂ := (abs_le.mp (hA ha hx)).1
  have h₃ := (abs_le.mp (hB (sub_nonneg.mpr hb) (hS hx hy he _ ⟨ha.trans hab,hb⟩))).1
  have h₄ := hy.prefix_bound hp ⟨ha.trans hab,hb⟩ he
  have h₅ : cost P a u y + action P u y a b = cost P b u y :=
    hy.action_add hp le_rfl ha hab hb
  unfold reduced at h₁ h₂ h₃ h₄
  unfold excess at h₄
  apply le_trans _ (le_max_right _ _)
  linarith only [h₁,h₂,h₃,h₄,h₅,(hy.restrict hp.geometry ha (hab.trans hb)).value_le hp]

end HeatSelection
