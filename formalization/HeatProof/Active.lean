module

public import HeatProof.ExitPrice

/-!
# Limiting visits and a uniform bound on time outside a neighbourhood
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
variable {V : ℕ → Input g} {Y : ℕ → Path g} {X : ℕ → H g} {Durs q : ℕ → ℝ}
variable {W : H g → ℝ} {δ : ℝ}

variable {K : Set (H g)} {η : ℝ} {p : ℕ → ℝ}

theorem ValueLimit.visit_active (h : ValueLimit P W) (hp : Model P)
    (hc : c ∈ critical P) (hy : ∀ n, Heat P (Durs n) x (V n) (Y n))
    (ht : ∀ n, p n ∈ Icc 0 (Durs n)) (ht' : Tendsto (fun n => Durs n - p n) atTop atTop)
    (hl : Tendsto (fun n => Y n (p n)) atTop (𝓝 c))
    (hq : Tendsto q atTop (𝓝 δ))
    (he : ∀ n, cost P (Durs n) (V n) (Y n) - value P (Durs n) x ≤ q n) :
    c ∈ active P W x δ := by
  have hd := tendsto_atTop_mono (fun n => sub_le_self (Durs n) (ht n).1) ht'
  have hi := (hq.add ((h.point x).comp hd)).sub (h.variable_time hp hl ht')
  have hm := price_upper (V := V) (Y := Y) (Durs := p)
    (fun n => (hy n).restrict hp.geometry (ht n).1 (ht n).2) hl hi
    (Eventually.of_forall fun n => (hy n).prefix_bound hp (ht n) (he n))
  obtain ⟨r,hr⟩ := hp.price_finite hc x
  rw [hr,EReal.coe_le_coe_iff] at hm
  refine ⟨hc,?_⟩
  rw [hr,h.exit hp hc,← EReal.coe_add,EReal.coe_le_coe_iff]
  linarith only [hm]

theorem outside_trim (K : Set (H g)) (η : ℝ) (y : Path g) (hs : 0 ≤ s) (ht : s+1 ≤ T) :
    outside K η 0 T y ≤ outside K η 1 (T-s) y + s + 1 := by
  have h₁ : 1 ≤ T-s := by linarith
  have h₂ := sub_le_self T hs
  rw [← outside_add K η y zero_le_one (h₁.trans h₂),← outside_add K η y h₁ h₂]
  linarith only [outside_le K η y zero_le_one,outside_le K η y h₂]

theorem ValueLimit.uniform_time (h : ValueLimit P W) (hp : Model P)
    (hk : active P W x δ ⊆ K) (hη : 0 < η) :
    ∃ ε B : ℝ, 0 < ε ∧ ∀ {T : ℝ} {u : Input g} {y : Path g},
      Heat P T x u y → cost P T u y - value P T x ≤ δ+ε → outside K η 0 T y ≤ B := by
  by_contra! hn
  choose L V Y hy he ho using fun n : ℕ => hn _ (2*(n:ℝ)+1) (Interpolation.mesh_pos n)
  have h₁ (n : ℕ) : (n:ℝ)+1 ≤ L n := by
    linarith only [ho n,outside_le K η (Y n) (hy n).1,Nat.cast_nonneg (α := ℝ) n]
  let A (n : ℕ) := {r ∈ Icc 1 (L n - n) | ∀ c ∈ K, η ≤ dist (Y n r) c}
  have ha (n : ℕ) : A n ⊆ Icc 1 (L n) := fun _ hr =>
    ⟨hr.1.1,hr.1.2.trans (sub_le_self _ (Nat.cast_nonneg _))⟩
  have hm : Tendsto (fun n => volume.real (A n)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    change (n:ℝ) ≤ outside K η 1 (L n-n) (Y n)
    linarith only [ho n,outside_trim K η (Y n) (Nat.cast_nonneg n) (h₁ n)]
  obtain ⟨c,hc,σ,p,hσ,hp',hl⟩ := hp.visit_limit (X := fun _ => x)
    (R := ‖x‖) (V := V) (Y := Y) (Durs := L) (E := δ+1)
    (fun _ => le_rfl) hy (fun n => (he n).trans (add_le_add_right (Interpolation.mesh_le n) _)) ha hm
  have ht (n : ℕ) : p n ∈ Icc 0 (L (σ n)) :=
    Icc_subset_Icc zero_le_one le_rfl (ha _ (hp' n))
  have ht' : Tendsto (fun n => L (σ n) - p n) atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop.comp hσ)
    intro n
    change (σ n : ℝ) ≤ _
    linarith only [(hp' n).1.2]
  have hq := (Interpolation.mesh_tendsto.comp hσ).const_add δ
  rw [add_zero] at hq
  have hc' := h.visit_active (V := V ∘ σ) (Y := Y ∘ σ) (Durs := L ∘ σ)
    hp hc (fun n => hy _) ht ht' hl hq (fun n => he _)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hl η hη).exists
  exact hn.not_ge ((hp' n).2 c (hk hc'))

theorem eventual_bound_nat {f : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n ≤ M) :
    ∃ B : ℝ, ∀ n, f n ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨C,hC⟩ := ((finite_Iio N).image f).bddAbove
  refine ⟨max C M,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact le_max_of_le_left (hC ⟨n,hn,rfl⟩)
  · exact le_max_of_le_right (hN n hn)

theorem ValueLimit.bounded_time (h : ValueLimit P W) (hp : Model P)
    (hk : active P W x δ ⊆ K) : BoundedTime P x δ K := by
  intro T V Y _ hy he η hη
  obtain ⟨ε,B,hε,hB⟩ := h.uniform_time hp hk hη
  exact eventual_bound_nat (M := B) ((he ε hε).mono fun n hn => hB (hy n) hn)

theorem ValueLimit.active_nonempty (h : ValueLimit P W) (hp : Model P) (x : H g) :
    (active P W x 0).Nonempty := by
  by_contra! he
  obtain ⟨ε,B,hε,hB⟩ := h.uniform_time hp (K := ∅) (by rw [he]) one_pos
  obtain ⟨T,hT⟩ := exists_gt (max 0 B)
  obtain ⟨ht,hb⟩ := max_lt_iff.mp hT
  obtain ⟨u,y,hy,hc⟩ := hp.optimal_exists ht.le x
  have h₁ := hB hy.1 (by rw [hc]; linarith)
  rw [outside_all _ _ _ ht.le (by simp),sub_zero] at h₁
  exact hb.not_ge h₁

theorem ValueLimit.correction (h : ValueLimit P W) (hp : Model P) : IsCorrection P W := by
  refine ⟨fun _ hx => ⟨h.exit hp hx,hp.price_finite hx⟩,fun x => ⟨?_,?_⟩⟩
  · obtain ⟨a,ha,he⟩ := h.active_nonempty hp x
    rw [add_zero] at he
    exact ⟨a,ha,he.antisymm (h.lower hp x ha)⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact h.lower hp x ha

end HeatSelection
