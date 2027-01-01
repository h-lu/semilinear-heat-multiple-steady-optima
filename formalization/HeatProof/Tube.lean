module

public import HeatProof.StaticArc

/-!
# Closed tubes and limits of bounded-cost arcs on a fixed window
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

variable {K Q : Set (H g)} {X : ℕ → H g} {V : ℕ → Input g} {Y : ℕ → Path g}

theorem separated (hK : IsClosed K) (hx : x ∉ K) : ∃ η > 0, ∀ c ∈ K, η ≤ dist x c := by
  obtain ⟨η,hη,h⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hx
  exact ⟨η,hη,fun c hc => le_of_not_gt fun he => h
    (Metric.mem_ball.mpr ((dist_comm c x).trans_lt he)) hc⟩

theorem outside_positive (hK : IsClosed K) (hT : 0 < T) (hy : ContinuousOn y (Icc 0 T))
    (ht : t ∈ Icc 0 T) (hn : y t ∉ K) :
    ∃ η > 0, 0 < outside K η 0 T y := by
  obtain ⟨ε,hε,he⟩ := separated hK hn
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousOn_iff.mp hy t ht (ε/2) (half_pos hε)
  let a := max 0 (t-δ/2)
  let b := min T (t+δ/2)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : b ≤ T := min_le_left _ _
  have hab : a < b := by
    unfold a b
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    exact ⟨⟨hT,by linarith [ht.1]⟩,by constructor <;> linarith [ht.2]⟩
  refine ⟨ε/2,half_pos hε,lt_of_lt_of_le ?_ (outside_mono _ _ _ ha hb)⟩
  rw [outside_all _ _ _ hab.le]
  · exact sub_pos.mpr hab
  intro r hr c hc
  have hd' : dist r t < δ := by
    rw [Real.dist_eq,abs_lt]
    have h₁ := (le_max_right 0 (t-δ/2)).trans hr.1
    have h₂ := hr.2.trans (min_le_right T (t+δ/2))
    constructor <;> linarith only [h₁,h₂,hδ]
  have h := hd r (Icc_subset_Icc ha hb hr) hd'
  linarith only [he c hc,h,dist_triangle_left (y t) c (y r),dist_comm (y t) (y r),
    dist_comm c (y r)]

theorem inside_of_outside_limit (hK : IsClosed K) (hT : 0 < T)
    (hy : ContinuousOn y (Icc 0 T)) (hl : TendstoUniformlyOn Y y atTop (Icc 0 T))
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (ho : ∀ n, outside K (q n) 0 T (Y n) ≤ q n) :
    MapsTo y (Icc 0 T) K := by
  intro r hr
  by_contra hn
  obtain ⟨η,hη,he⟩ := outside_positive hK hT hy hr hn
  obtain ⟨n,hn,hδ,h⟩ := ((hq.eventually_lt_const (half_pos hη)).and
    ((hq.eventually_lt_const he).and (Metric.tendstoUniformlyOn_iff.mp hl _ (half_pos hη)))).exists
  have hi := outside_transfer K (η/2) (fun r hr => (h r hr).le)
  rw [add_halves] at hi
  have hm : outside K (η/2) 0 T (Y n) ≤ outside K (q n) 0 T (Y n) := by
    unfold outside
    apply measureReal_mono _ (ne_of_lt (measure_lt_top_mono (Set.sep_subset _ _) measure_Icc_lt_top))
    exact fun r h' => ⟨h'.1,fun c hc => hn.le.trans (h'.2 c hc)⟩
  exact hδ.not_ge (hi.trans (hm.trans (ho n)))

theorem Heat.lsc_subseq (hp : Model P) (hy : ∀ k, Heat P T (X k) (V k) (Y k))
    (hx : Tendsto X atTop (𝓝 x)) (hc : ∀ k, cost P T (V k) (Y k) ≤ M) :
    ∃ u y, Heat P T x u y ∧ cost P T u y ≤ M ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ TendstoUniformlyOn (Y ∘ σ) y atTop (Icc 0 T) := by
  obtain ⟨b,z,hz,σ,hσ,hw,hl⟩ := Heat.cost_subseq hp hy hx hc
  obtain ⟨d,hd,τ,hτ,hc'⟩ := (isCompact_Icc (a := 0) (b := M)).tendsto_subseq
    (x := fun k => cost P T (V (σ k)) (Y (σ k)))
    (fun k => ⟨hp.cost_nonneg _ _ _,hc _⟩)
  have h := Heat.limit_cost (X := X ∘ σ ∘ τ) (V := V ∘ σ ∘ τ) (Y := Y ∘ σ ∘ τ)
    hp (fun k => hy _) hz (hw.subseq hτ) (uniform_subseq hl hτ) hc'
  exact ⟨_,_,hz,h.1.trans hd.2,σ,hσ,hl⟩

theorem Model.tube_window (hp : Model P) (hT : 0 < T) (hQ : IsCompact Q) (hK : IsClosed K)
    (he : ∀ {x : H g} {u : Input g} {y : Path g}, Heat P T x u y →
      MapsTo y (Icc 0 T) K → M < excess P T u y) :
    ∃ η d : ℝ, 0 < η ∧ 0 < d ∧ ∀ {x : H g} {u : Input g} {y : Path g},
      x ∈ Q → Heat P T x u y → excess P T u y ≤ M → d ≤ outside K η 0 T y := by
  by_contra! hn
  choose X V Y hx hy hc ho using fun k => hn _ _ (Interpolation.mesh_pos k)
    (Interpolation.mesh_pos k)
  obtain ⟨x,_,σ,hσ,hl⟩ := hQ.tendsto_subseq hx
  obtain ⟨u,y,h,hc',τ,hτ,hl'⟩ := Heat.lsc_subseq (V := V ∘ σ) (Y := Y ∘ σ)
    (M := M+rho P*T) hp (fun k => hy _) hl (fun k => sub_le_iff_le_add.mp (hc _))
  have hm : Tendsto Interpolation.mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm' := inside_of_outside_limit hK hT h.2.2.1 hl' (hm.comp (hσ.comp hτ).tendsto_atTop)
    (fun n => (ho _).le)
  exact (he h hm').not_ge (sub_le_iff_le_add.mpr hc')

end HeatSelection
