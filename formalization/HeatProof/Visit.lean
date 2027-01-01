module

public import HeatProof.Returns

/-!
# Extraction of a critical state from unbounded occupation time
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

theorem Interpolation.mesh_le (n : ℕ) : Interpolation.mesh n ≤ 1 :=
  div_le_self zero_le_one (by simp)

theorem Interpolation.mesh_tendsto : Tendsto Interpolation.mesh atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem Model.return_limit (hp : Model P)
    (hy : ∀ n, Heat P (Durs n) (X n) (V n) (Y n))
    (hs : ∀ n, StateBound (Y n) (Durs n) S) (hl : ∀ n, 1 ≤ Durs n)
    (h : Tendsto X atTop (𝓝 x)) (hq : Tendsto q atTop (𝓝 0))
    (hd : ∀ n, dist (X n) (Y n (Durs n)) ≤ q n)
    (he : ∀ n, excess P (Durs n) (V n) (Y n) ≤ q n) : x ∈ critical P := by
  choose Z hZ hD using fun n => (hy n).close hp (hl n)
  have h₁ : Tendsto (fun n => dist (X n) (Z n 0)) atTop (𝓝 0) := by
    have h₀ := (closing_pos hp.geometry).le
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hD n).trans (mul_le_mul_of_nonneg_left (hd n) h₀)) ?_
    simpa using hq.const_mul (closingFactor g)
  have h₂ := h.congr_dist h₁
  refine ⟨Durs,fun _ => 0,V,Z,fun n => ⟨hl _,hZ n,left_mem_Icc.mpr (hZ n).1.le⟩,?_,h₂⟩
  let A := replayFactor P * (S+‖target hp‖+1)
  have h₃ : Tendsto (fun n => q n + A*dist (X n) (Z n 0)) atTop (𝓝 0) := by
    simpa using hq.add (h₁.const_mul A)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃
    (Eventually.of_forall fun n => (hZ n).excess_nonneg hp)
  filter_upwards [h₁.eventually_lt_const one_pos] with n hn
  have hr := (hy n).replay_upper (hZ n).2.1 hp (hs n) hn.le
  have hi := he n
  unfold excess at hi
  unfold A
  linarith only [hr,hi]

theorem Model.visit_limit (hp : Model P)
    (hx : ∀ n, ‖X n‖ ≤ R) (hy : ∀ n, Heat P (Durs n) (X n) (V n) (Y n))
    (he : ∀ n, cost P (Durs n) (V n) (Y n) - value P (Durs n) (X n) ≤ E)
    {A : ℕ → Set ℝ} (ha : ∀ n, A n ⊆ Icc 1 (Durs n))
    (hA : Tendsto (fun n => volume.real (A n)) atTop atTop) :
    ∃ x ∈ critical P, ∃ (σ : ℕ → ℕ) (p : ℕ → ℝ), Tendsto σ atTop atTop ∧
      (∀ n, p n ∈ A (σ n)) ∧ Tendsto (fun n => Y (σ n) (p n)) atTop (𝓝 x) := by
  obtain ⟨S,_,_,hs⟩ := hp.bounded_states R E
  obtain ⟨K,hK,hk⟩ := hp.cut_compact R E one_pos
  choose B _ hB using fun n => hp.return_pair R E (Interpolation.mesh_pos n)
  choose i hi hi' using fun n =>
    ((eventually_ge_atTop n).and (hA.eventually (eventually_gt_atTop (B n)))).exists
  have ht := tendsto_atTop_mono hi tendsto_id
  choose p hpa r hra hl hd hc using fun n =>
    hB n (hx (i n)) (hy _) (he _) (ha _) (hi' n)
  have hp' (n : ℕ) := ha _ (hpa n)
  have hr' (n : ℕ) := ha _ (hra n)
  have h₁ (n : ℕ) := hk (hx (i n)) (hy _) (he _) _ (hp' n)
  obtain ⟨x,_,σ,hσ,hx'⟩ := hK.tendsto_subseq (x := fun n => Y (i n) (p n)) h₁
  refine ⟨x,?_,i ∘ σ,p ∘ σ,ht.comp hσ.tendsto_atTop,fun _ => hpa _,hx'⟩
  have h₂ (n : ℕ) := zero_le_one.trans (hp' n).1
  have h₃ (n : ℕ) : p n ≤ r n := by linarith only [hl n]
  exact hp.return_limit
    (V := fun n => offset (p (σ n)) (V (i (σ n))))
    (Y := fun n => offset (p (σ n)) (Y (i (σ n))))
    (Durs := fun n => r (σ n)-p (σ n))
    (fun n => (hy _).part hp.geometry (h₂ _) (h₃ _) (hr' _).2)
    (fun n => (hs (hx _) (hy _) (he _)).part (h₂ _) (h₃ _) (hr' _).2)
    (fun _ => hl _) hx' (Interpolation.mesh_tendsto.comp hσ.tendsto_atTop)
    (fun n => by rw [offset_end]; exact (hd _).le) (fun _ => hc _)

theorem Model.critical_nonempty (hp : Model P) : (critical P).Nonempty := by
  choose V Y hY he using fun n : ℕ => hp.optimal_exists
    (show (0:ℝ) ≤ n+2 by positivity) 0
  have hm : Tendsto (fun n : ℕ => volume.real (Icc (1:ℝ) (n+2))) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    rw [Real.volume_real_Icc_of_le (by linarith [(Nat.cast_nonneg (α := ℝ) n)])]
    linarith
  obtain ⟨x,hx,_⟩ := hp.visit_limit (Durs := fun n => n+2) (V := V) (Y := Y) (X := fun _ => 0)
    (R := 0) (E := 0) (A := fun n => Icc 1 (n+2)) (fun _ => norm_zero.le)
    (fun n => (hY n).1) (fun n => sub_nonpos.mpr (he n).le) (fun _ => Subset.rfl) hm
  exact ⟨x,hx⟩

end HeatSelection
