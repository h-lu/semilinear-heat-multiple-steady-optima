module

public import HeatProof.Drift

/-!
# Constant responses, periodic prices and critical states

The state is the only quantity required to close. No attainment of the
infimum over periods is needed in any argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {L T : ℝ} {a x : H g} {b : U g} {u : Input g} {y : Path g}

theorem Steady.heat (hs : Steady P a b) (hg : Allowed g) (ht : 0 ≤ T) :
    Heat P T a (fun _ => b) (fun _ => a) := by
  obtain ⟨h,F,hh,hF,e⟩ := (steady_iff_drift hg).mp hs
  refine ⟨ht, memLp_const _, continuousOn_const, rfl, fun _ _ _ => ?_⟩
  refine ⟨0,fun _ => h,fun _ => F,⟨MemLp.zero,memLp_const _,?_,Eventually.of_forall
    (fun _ => hh)⟩,memLp_const _,Eventually.of_forall (fun _ => ?_)⟩
  · intro t _
    simp
  · have he := inject_ae hg b
    rw [e] at he
    filter_upwards [he,hF,Lp.coeFn_zero ℝ 2 (dx g), Lp.coeFn_sub F h] with ξ h1 h2 h3 h4
    refine ⟨h2,?_⟩
    simp only [Pi.zero_apply,h3, ← h1,h4,Pi.sub_apply]
    ring

theorem Steady.loop (hs : Steady P a b) (hg : Allowed g) (hl : 0 < L) :
    Loop P L (fun _ => b) (fun _ => a) :=
  ⟨hl, hs.heat hg hl.le, rfl⟩

theorem cost_constant (P : Problem g) (a : H g) (b : U g) (ht : 0 ≤ T) :
    cost P T (fun _ => b) (fun _ => a) = T * running P a b := by
  rw [cost, integral_const, dt_univ ht,sub_zero,smul_eq_mul]

theorem Model.steadyCosts_nonempty (hp : Model P) : (steadyCosts P).Nonempty :=
  ⟨_,0,0,Steady.zero hp,rfl⟩

theorem Model.m_glb (hp : Model P) : IsGLB (steadyCosts P) (m P) := by
  refine isGLB_csInf hp.steadyCosts_nonempty ?_
  refine ⟨0,?_⟩
  rintro _ ⟨a,b,_,rfl⟩
  exact hp.running_nonneg a b

theorem Steady.m_le (hs : Steady P a b) (hp : Model P) : m P ≤ running P a b :=
  hp.m_glb.1 ⟨a,b,hs,rfl⟩

theorem mem_optima_iff (hp : Model P) :
    (a,b) ∈ optima P ↔ Steady P a b ∧ running P a b = m P := by
  constructor
  · rintro ⟨hs,hm⟩
    refine ⟨hs,le_antisymm (hp.m_glb.2 ?_) (hs.m_le hp)⟩
    rintro _ ⟨c,d,hcd,rfl⟩
    exact hm c d hcd
  · rintro ⟨hs,hm⟩
    exact ⟨hs,fun _ _ hcd => hm.le.trans (hcd.m_le hp)⟩

theorem mem_wells_iff : a ∈ wells P ↔ ∃ b, (a,b) ∈ optima P := by
  constructor
  · rintro ⟨⟨x,b⟩,h,rfl⟩
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨(a,b),h,rfl⟩

theorem Model.steady_subset_means (hp : Model P) : steadyCosts P ⊆ means P := by
  rintro _ ⟨a,b,hs,rfl⟩
  refine ⟨1,_,_,hs.loop hp.geometry one_pos,?_⟩
  rw [cost_constant _ _ _ zero_le_one, div_one,one_mul]

theorem Model.means_nonempty (hp : Model P) : (means P).Nonempty :=
  hp.steadyCosts_nonempty.mono hp.steady_subset_means

theorem Model.rho_glb (hp : Model P) : IsGLB (means P) (rho P) := by
  refine isGLB_csInf hp.means_nonempty ?_
  refine ⟨0,?_⟩
  rintro _ ⟨L,u,y,hl,rfl⟩
  exact div_nonneg (hp.cost_nonneg _ _ _) hl.1.le

theorem Model.rho_nonneg (hp : Model P) : 0 ≤ rho P := by
  apply hp.rho_glb.2
  rintro _ ⟨L,u,y,hl,rfl⟩
  exact div_nonneg (hp.cost_nonneg _ _ _) hl.1.le

theorem Model.rho_le_m (hp : Model P) : rho P ≤ m P :=
  hp.m_glb.2 fun _ hx => hp.rho_glb.1 (hp.steady_subset_means hx)

theorem Model.m_nonneg (hp : Model P) : 0 ≤ m P := hp.rho_nonneg.trans hp.rho_le_m

theorem Loop.lower (hl : Loop P L u y) (hp : Model P) :
    rho P ≤ cost P L u y / L := hp.rho_glb.1 ⟨L,u,y,hl,rfl⟩

theorem Loop.excess_nonneg (hl : Loop P L u y) (hp : Model P) :
    0 ≤ cost P L u y - rho P * L := sub_nonneg.mpr ((le_div_iff₀ hl.1).mp (hl.lower hp))

theorem Model.cheaper_iff (hp : Model P) :
    rho P < m P ↔ ∃ L u y, Loop P L u y ∧ cost P L u y / L < m P := by
  constructor
  · intro h
    obtain ⟨_,⟨L,u,y,hl,rfl⟩,_,h'⟩ := hp.rho_glb.exists_between h
    exact ⟨L,u,y,hl,h'⟩
  · rintro ⟨L,u,y,hl,h⟩
    exact (hl.lower hp).trans_lt h

theorem Model.rho_eq_iff (hp : Model P) :
    rho P = m P ↔ ∀ L u y, Loop P L u y → m P * L ≤ cost P L u y := by
  constructor
  · intro he L u y hl
    rw [← he]
    exact (le_div_iff₀ hl.1).mp (hl.lower hp)
  · intro h
    apply le_antisymm hp.rho_le_m
    apply hp.rho_glb.2
    rintro _ ⟨L,u,y,hl,rfl⟩
    exact (le_div_iff₀ hl.1).mpr (h _ _ _ hl)

theorem Model.wells_subset_critical (hp : Model P) (he : rho P = m P) :
    wells P ⊆ critical P := by
  intro a ha
  obtain ⟨b,hb⟩ := mem_wells_iff.mp ha
  obtain ⟨hs,hm⟩ := (mem_optima_iff hp).mp hb
  refine ⟨fun _ => 1,fun _ => 0,fun _ _ => b,fun _ _ => a,
    fun _ => ⟨le_rfl,hs.loop hp.geometry one_pos,left_mem_Icc.mpr zero_le_one⟩,?_,
    tendsto_const_nhds⟩
  simpa only [cost_constant _ _ _ zero_le_one, he, hm, one_mul,mul_one,sub_self]
    using (show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds)

end HeatSelection
