module

public import HeatProof.Dissipation

/-!
# Actual strong heat balance and its relation to the reviewed graph

All three time-dependent terms have the prescribed square integrability.
The forcing for a control is its extension by zero on the punctured ball.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {s t T : ℝ} {x : H g} {y z v h W W' : Path g} {u w : Input g}

/-- Strong equation on a single time interval, with a general distributed force. -/
def Balance (P : Problem g) (s t : ℝ) (y W : Path g) : Prop :=
  ∃ v h F, Derivatives s t y v h ∧ MemLp F 2 (dt s t) ∧
    ∀ᵐ r ∂dt s t, Reaction P (y r) (F r) ∧ v r - h r + F r = W r

def force (hg : Allowed g) (u : Input g) : Path g := fun r => inject hg (u r)

theorem force_mem (hg : Allowed g) (hu : MemLp u 2 (dt s t)) :
    MemLp (force hg u) 2 (dt s t) :=
  (inject hg).toContinuousLinearMap.comp_memLp' hu

theorem Derivatives.restrict (hd : Derivatives s T y v h) {a b : ℝ} (ha : s ≤ a) (hb : b ≤ T) :
    Derivatives a b y v h :=
  ⟨hd.1.mono_measure (dt_mono ha hb),hd.2.1.mono_measure (dt_mono ha hb),
    (hd.primitive.restrict ha hb).2, ae_mono (dt_mono ha hb) hd.2.2.2⟩

theorem Balance.restrict (he : Balance P s T y W) {a b : ℝ} (ha : s ≤ a) (hb : b ≤ T) :
    Balance P a b y W := by
  obtain ⟨v,h,F,hd,hf,hb'⟩ := he
  exact ⟨v,h,F,hd.restrict ha hb,hf.mono_measure (dt_mono ha hb),ae_mono (dt_mono ha hb) hb'⟩

theorem Balance.congr (he : Balance P s T y W) (hy : EqOn y z (Icc s T))
    (hW : W =ᵐ[dt s T] W') (hs : s ≤ T) : Balance P s T z W' := by
  obtain ⟨v,h,F,hd,hf,hb⟩ := he
  refine ⟨v,h,F,⟨hd.1,hd.2.1,?_,?_⟩,hf,?_⟩
  · intro r hr
    rw [← hy hr, ← hy (left_mem_Icc.mpr hs)]
    exact hd.2.2.1 r hr
  · filter_upwards [hd.2.2.2, dt_ae_closed s T] with r hd' hr
    rw [← hy hr]
    exact hd'
  · filter_upwards [hb,hW,dt_ae_closed s T] with r hb' hW' hr
    rw [← hy hr, ← hW']
    exact hb'

theorem Balance.drift (he : Balance P s T y W) :
    ∃ v, Primitive s T y v ∧ MemLp v 2 (dt s T) ∧
      ∀ᵐ r ∂dt s T, Drift P (y r) (W r - v r) := by
  obtain ⟨v,h,F,hd,hf,hb⟩ := he
  refine ⟨v,hd.primitive,hd.1,?_⟩
  filter_upwards [hd.2.2.2,hb] with r hd' hb'
  refine ⟨h r,F r,hd',hb'.1,?_⟩
  rw [← hb'.2]
  abel

theorem heat_iff_balance (hg : Allowed g) :
    Heat P T x u y ↔ 0 ≤ T ∧ MemLp u 2 (dt 0 T) ∧ ContinuousOn y (Icc 0 T) ∧
      y 0 = x ∧ ∀ s : ℝ, 0 < s → s < T → Balance P s T y (force hg u) := by
  unfold Heat Balance
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine forall_congr' fun s => forall_congr' fun _ => forall_congr' fun _ => ?_
  refine exists_congr fun v => exists_congr fun h => exists_congr fun F => ?_
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro he
    filter_upwards [he] with r hr
    refine ⟨hr.mono fun _ hξ => hξ.1,Lp.ext ?_⟩
    filter_upwards [hr,Lp.coeFn_sub (v r) (h r),Lp.coeFn_add (v r - h r) (F r),
      inject_ae hg (u r)] with ξ hξ h1 h2 h3
    simp only [force,h2,h3,Pi.add_apply,h1,Pi.sub_apply,hξ.2]
  · intro he
    filter_upwards [he] with r hr
    have heq : ⇑(v r - h r + F r) = ⇑(inject hg (u r)) := by rw [hr.2]; rfl
    filter_upwards [hr.1,Lp.coeFn_sub (v r) (h r),Lp.coeFn_add (v r - h r) (F r),
      inject_ae hg (u r)] with ξ hξ h1 h2 h3
    refine ⟨hξ,?_⟩
    rw [← h3, ← heq,h2,Pi.add_apply,h1,Pi.sub_apply]

theorem Heat.balance (hy : Heat P T x u y) (hg : Allowed g) (hs : 0 < s) (hst : s < t)
    (ht : t ≤ T) : Balance P s t y (force hg u) :=
  (((heat_iff_balance hg).mp hy).2.2.2.2 s hs (hst.trans_le ht)).restrict le_rfl ht

theorem Heat.restrict (hy : Heat P T x u y) (hg : Allowed g) (ht : 0 ≤ t) (h : t ≤ T) :
    Heat P t x u y :=
  (heat_iff_balance hg).mpr ⟨ht,hy.2.1.mono_measure (dt_mono le_rfl h),
    hy.2.2.1.mono (Icc_subset_Icc le_rfl h),hy.2.2.2.1,fun _ hs hst => hy.balance hg hs hst h⟩

theorem Heat.congr (hy : Heat P T x u y) (hg : Allowed g) (hu : u =ᵐ[dt 0 T] w)
    (he : EqOn y z (Icc 0 T)) : Heat P T x w z := by
  refine (heat_iff_balance hg).mpr ⟨hy.1,hy.2.1.ae_eq hu,hy.2.2.1.congr he.symm,
    (he (left_mem_Icc.mpr hy.1)).symm.trans hy.2.2.2.1,fun s hs hst => ?_⟩
  refine (hy.balance hg hs hst le_rfl).congr (he.mono (Icc_subset_Icc hs.le le_rfl)) ?_ hst.le
  filter_upwards [ae_mono (dt_mono hs.le (le_refl T)) hu] with r hr using
    congrArg (inject hg) hr

end HeatSelection
