module

public import HeatProof.Interpolation

/-!
# Smooth monotone approximants evaluated along moving arguments
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


namespace Interpolation

def mesh (k : ℕ) : ℝ := 1 / ((k:ℝ) + 1)

theorem mesh_pos (k : ℕ) : 0 < mesh k := by unfold mesh; positivity

def samples (k : ℕ) : ℕ := 2*k*(k+1)

theorem right_end (k : ℕ) : -(k:ℝ) + samples k * mesh k = (k:ℝ) := by
  unfold mesh samples
  push_cast
  field_simp
  ring

def raw (f : ℝ → ℝ) (k : ℕ) := grid f (-(k:ℝ)) (mesh k) (samples k)

def approx (f : ℝ → ℝ) (k : ℕ) (x : ℝ) := raw f k x - raw f k 0

theorem approx_smooth (f : ℝ → ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (approx f k) := (smooth f _ _ _).sub contDiff_const

theorem approx_zero (f : ℝ → ℝ) (k : ℕ) : approx f k 0 = 0 := sub_self _

theorem approx_mono {f : ℝ → ℝ} (hf : Monotone f) (k : ℕ) : Monotone (approx f k) :=
  fun _ _ h => sub_le_sub_right (mono hf (mesh_pos k) (samples k) h) _

theorem approx_lip (f : ℝ → ℝ) (k : ℕ) : ∃ K, LipschitzWith K (approx f k) := by
  obtain ⟨K,hK⟩ := globally_lipschitz f (-(k:ℝ)) (mesh_pos k) (samples k)
  exact ⟨_,hK.sub (LipschitzWith.const _)⟩

theorem raw_limit {f : ℝ → ℝ} (hf : Monotone f) (hc : Continuous f)
    {k : ℕ → ℕ} {x : ℕ → ℝ} {a : ℝ}
    (hk : Tendsto k atTop atTop) (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun i => raw f (k i) (x i)) atTop (𝓝 (f a)) := by
  have h1 : Tendsto (fun i => (k i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have h2 : Tendsto (fun i => mesh (k i)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  have he : ∀ᶠ i in atTop, f (x i - mesh (k i)) ≤ raw f (k i) (x i) ∧
      raw f (k i) (x i) ≤ f (x i + mesh (k i)) := by
    filter_upwards [hx.abs.eventually (gt_mem_nhds (lt_add_one |a|)),
      h1.eventually (eventually_ge_atTop (|a|+1))] with i hi hi'
    apply bounds hf (mesh_pos (k i))
    rw [right_end]
    exact abs_le.mp (hi.le.trans hi')
  have hlo : Tendsto (fun i => x i - mesh (k i)) atTop (𝓝 a) := by simpa using hx.sub h2
  have hhi : Tendsto (fun i => x i + mesh (k i)) atTop (𝓝 a) := by simpa using hx.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((hc.tendsto a).comp hlo) ((hc.tendsto a).comp hhi)
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

theorem approx_limit {f : ℝ → ℝ} (hf : Monotone f) (hc : Continuous f) (hz : f 0 = 0)
    {k : ℕ → ℕ} {x : ℕ → ℝ} {a : ℝ}
    (hk : Tendsto k atTop atTop) (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun i => approx f (k i) (x i)) atTop (𝓝 (f a)) := by
  simpa only [approx,hz,sub_zero] using (raw_limit hf hc hk hx).sub
    (raw_limit hf hc hk (tendsto_const_nhds (x := (0:ℝ))))

end Interpolation
end HeatSelection
