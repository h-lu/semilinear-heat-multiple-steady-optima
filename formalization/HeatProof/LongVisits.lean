module

public import HeatProof.Active

/-!
# Repetitions with unbounded time away from a closed set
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

variable {K : Set (H g)} {η : ℝ}

theorem Model.low_loop_subseq (hp : Model P)
    (hL : ∀ n, 1 ≤ Durs n ∧ Loop P (Durs n) (V n) (Y n) ∧
        excess P (Durs n) (V n) (Y n) ≤ 1) (h : Tendsto (fun n => Y n 0) atTop (𝓝 c)) :
    ∃ (z : Path g) (σ : ℕ → ℕ), z 0 = c ∧ ContinuousOn z (Icc 0 1) ∧ StrictMono σ ∧
      TendstoUniformlyOn (Y ∘ σ) z atTop (Icc 0 1) := by
  obtain ⟨R,_,hr⟩ := hp.loop_initial_bound
  obtain ⟨E,_,he⟩ := hp.error_bound R 1
  obtain ⟨C,_,hC⟩ := hp.window_bound R E 1
  have hc (n : ℕ) : cost P 1 (V n) (Y n) ≤ C := by
    obtain ⟨hl,hy,hq⟩ := hL n
    have hx := hr hl hy hq
    exact hC hx hy.2.1 (he hx hy.2.1 hq) le_rfl zero_le_one hl (sub_zero _).le
  obtain ⟨v,z,hz,_,σ,hσ,hl⟩ := Heat.lsc_subseq hp
    (fun n => (hL n).2.1.2.1.restrict hp.geometry zero_le_one (hL n).1) h hc
  exact ⟨z,σ,hz.2.2.2.1,hz.2.2.1,hσ,hl⟩

theorem Model.resident_periods (hp : Model P) (hc : c ∈ critical P) (hk : IsClosed K)
    (hn : c ∉ K) :
    ∃ (η : ℝ) (L : ℕ → ℝ) (V : ℕ → Input g) (Y : ℕ → Path g), 0 < η ∧
      (∀ n, 1 ≤ L n ∧ Loop P (L n) (V n) (Y n) ∧ excess P (L n) (V n) (Y n) ≤ 1) ∧
      Tendsto (fun n => excess P (L n) (V n) (Y n)) atTop (𝓝 0) ∧
      Tendsto (fun n => Y n 0) atTop (𝓝 c) ∧
      Tendsto (fun n => outside K (η+η) 0 (L n) (Y n)) atTop atTop := by
  obtain ⟨L,V,Y,_,hL,he,h⟩ := hp.critical_sequence hc
  obtain ⟨z,σ,hz,hz',hσ,hl⟩ := hp.low_loop_subseq hL h
  obtain ⟨ε,hε,hp'⟩ := outside_positive hk one_pos hz' (left_mem_Icc.mpr zero_le_one)
    (by rwa [hz])
  let η := ε/4
  have hη : 0 < η := by unfold η; positivity
  let d := outside K ε 0 1 z
  have h₀ : 0 < d := hp'
  have hOut : ∀ᶠ j in atTop, d ≤ outside K (η+η) 0 (L (σ j)) (Y (σ j)) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl _ (half_pos hε)] with j hj
    have hi := outside_transfer K (η+η) (fun r hr => (hj r hr).le)
    rw [show η+η+ε/2 = ε by unfold η;ring] at hi
    exact hi.trans (outside_mono _ _ _ le_rfl (hL _).1)
  choose i hi hO hE using fun n => ((eventually_ge_atTop n).and
    (hOut.and ((he.comp hσ.tendsto_atTop).eventually_lt_const
      (sq_pos_of_pos (Interpolation.mesh_pos n))))).exists
  let j := σ ∘ i
  have hj : Tendsto j atTop atTop := hσ.tendsto_atTop.comp (tendsto_atTop_mono hi tendsto_id)
  choose U Z hZ h0 hJ ho using fun n => (hL (j n)).2.1.copies hp (Nat.succ_pos n)
  let D (n : ℕ) := (↑(n+1:ℕ):ℝ)*L (j n)
  have hb (n : ℕ) : excess P (D n) (U n) (Z n) ≤ Interpolation.mesh n := by
    have h₁ : excess P (L (j n)) (V (j n)) (Y (j n)) < Interpolation.mesh n ^ 2 := hE n
    have h₂ := mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg (α := ℝ) (n+1))
    unfold excess D
    rw [hJ]
    unfold excess at h₂
    have h₃ : (↑(n+1:ℕ):ℝ)*Interpolation.mesh n^2 = Interpolation.mesh n := by
      unfold Interpolation.mesh
      rw [Nat.cast_succ]
      field_simp
    linarith only [h₂,h₃]
  refine ⟨η,D,U,Z,hη,fun n => ⟨?_,hZ n,(hb n).trans (Interpolation.mesh_le n)⟩,
    squeeze_zero (fun n => (hZ n).excess_nonneg hp) hb Interpolation.mesh_tendsto,
    (h.comp hj).congr (fun n => (h0 n).symm),?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos n) (hL _).1
  · apply tendsto_atTop_mono _ ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop h₀)
    intro n
    unfold D
    rw [ho,mul_comm d]
    exact mul_le_mul (by exact_mod_cast Nat.le_succ n) (hO n) h₀.le (Nat.cast_nonneg _)


theorem Model.resident_segments (hp : Model P) (hc : c ∈ critical P) (hk : IsClosed K)
    (hn : c ∉ K) (hX : Tendsto X atTop (𝓝 c)) :
    ∃ (η : ℝ) (L : ℕ → ℝ) (V : ℕ → Input g) (Y : ℕ → Path g), 0 < η ∧
      (∀ n, Heat P (L n) (X n) (V n) (Y n)) ∧
      Tendsto (fun n => excess P (L n) (V n) (Y n)) atTop (𝓝 0) ∧
      Tendsto (fun n => Y n (L n)) atTop (𝓝 c) ∧
      Tendsto (fun n => outside K η 0 (L n) (Y n)) atTop atTop := by
  obtain ⟨η,L,V,Y,hη,hL,he,h,hO⟩ := hp.resident_periods hc hk hn
  obtain ⟨S,_,hs⟩ := hp.low_loop_bound
  choose Z hz _ using fun n => hp.heat_exists (hL n).2.1.1.le (X n) (hL n).2.1.2.1.2.1
  have h' : Tendsto (fun n => Y n (L n)) atTop (𝓝 c) := h.congr fun n => (hL n).2.1.2.2.symm
  obtain ⟨hc',he'⟩ := Heat.replay_limit (X := fun n => Y n 0) (V := V) (Y := Y) (Durs := L)
    hp (fun n => (hL n).2.1.2.1) (fun n => hs (hL n).1 (hL n).2.1 (hL n).2.2)
    hz h hX h'
  refine ⟨η,L,V,Z,hη,hz,?_,hc',?_⟩
  · simpa only [sub_add_cancel,add_zero] using he'.add he
  · have hd := h.dist hX
    rw [dist_self] at hd
    refine tendsto_atTop_mono' atTop ?_ hO
    filter_upwards [hd.eventually_lt_const hη] with n hn'
    exact outside_transfer K η (fun _ ht =>
      ((hL n).2.1.2.1.nonexpansive (hz n) hp ht).trans hn'.le)

theorem Model.long_entry (hp : Model P) (hc : c ∈ critical P) (hk : IsClosed K)
    (hn : c ∉ K) {r : ℝ} (hr : d P x c = (r:EReal)) :
    ∃ (η : ℝ) (L : ℕ → ℝ) (V : ℕ → Input g) (Y : ℕ → Path g) (q : ℕ → ℝ),
      0 < η ∧ (∀ n, Heat P (L n) x (V n) (Y n)) ∧
      Tendsto q atTop (𝓝 r) ∧ (∀ n, excess P (L n) (V n) (Y n) ≤ q n) ∧
      Tendsto (fun n => Y n (L n)) atTop (𝓝 c) ∧
      Tendsto (fun n => outside K η 0 (L n) (Y n)) atTop atTop := by
  obtain ⟨A,V,Y,hY,hy,he⟩ := arrival_sequence hr.le
  obtain ⟨η,B,U,Z,hη,hZ,he',hc',hO⟩ := hp.resident_segments hc hk hn hy
  refine ⟨η,fun n => A n+B n,fun n => joinAt (A n) (V n) (U n),
    fun n => joinAt (A n) (Y n) (Z n),
    fun n => r + Interpolation.mesh n + excess P (B n) (U n) (Z n),
    hη,fun n => (hY n).join (hZ n) hp,?_,?_,?_,?_⟩
  · simpa only [add_zero] using (Interpolation.mesh_tendsto.const_add r).add he'
  · intro n
    rw [(hY n).join_excess (hZ n) hp]
    exact add_le_add_left (he n) _
  · exact hc'.congr fun n => ((hY n).join_end (hZ n)).symm
  · refine tendsto_atTop_mono ?_ hO
    intro n
    rw [outside_join K η (hY n).1 (hZ n).1 (hZ n).2.2.2.1.symm]
    exact le_add_of_nonneg_left (outside_nonneg _ _ _ _ _)

end HeatSelection
