module

public import HeatProof.CentralPath

/-!
# Solving the full reference equation with prescribed central coordinates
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

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}

namespace Decay
variable (d : Decay D) {δ M K : ℝ}


theorem solve (hδ : 0 < δ) (hz : δ ≤ d.k) (hc : Continuous f)
    (hg : Growth δ f) (a b : ℝ) :
    ∃ X, Arc D.ref univ X f ∧ Growth δ X ∧ D.posCoord (X 0) = a ∧ D.velCoord (X 0) = b := by
  obtain ⟨R,hR,hr⟩ := hg
  have ho : FastOn D univ (fun t => D.fast (f t)) := by
    intro t _
    exact ⟨D.pos_fast _,D.vel_fast _⟩
  obtain ⟨Y,hy,hy',hY⟩ := d.fast_solve hδ.le hz (D.fast.continuous.comp hc)
    ho (hr.map D.fast).growth
  let u := fun t => D.velCoord (f t)
  let p := fun t => D.posCoord (f t)
  let v := initial_integral b u
  let q := initial_integral a (v+p)
  have hu : Continuous u := D.velCoord.continuous.comp hc
  have hp : Continuous p := D.posCoord.continuous.comp hc
  have hv : Continuous v := initial_cont b hu
  have hq : Continuous q := initial_cont a (hv.add hp)
  have ht := plane_arc D hq hv hu hp (fun s t => initial_diff a s t (hv.add hp))
    (fun s t => initial_diff b s t hu)
  have hh := hy.add ht
  have he : (D.fast ∘ f)+(fun t => plane D (p t) (u t)) = f := by
    funext t
    change D.fast (f t)+D.center (f t) = f t
    rw [D.fast_eq,sub_add_cancel]
  rw [he] at hh
  have hb := initial_bound b hδ (hr.map D.velCoord)
  have ha := initial_bound a hδ (hb.add (hr.map D.posCoord))
  obtain ⟨K,hK,hk⟩ := hY
  refine ⟨_,hh,(hk.add (plane_bound D ha hb)).growth,?_,?_⟩
  · simp only [Pi.add_apply,map_add,plane_pos,(hy' 0 trivial).1,zero_add]
    simp [q,initial_integral]
  · simp only [Pi.add_apply,map_add,plane_vel,(hy' 0 trivial).2,zero_add]
    simp [v,initial_integral]

theorem projected (hδ : 0 ≤ δ) (hz : δ ≤ d.k) (h : Arc D.ref univ X f)
    (hx : Growth δ X) (hf : ExpBound δ R f) :
    ExpBound δ (d.C*(‖D.fast‖*R)) (fun t => D.fast (X t)) := by
  obtain ⟨M,hM,hm⟩ := hx
  exact d.whole hδ hz h.fast (fun t _ => ⟨D.pos_fast _,D.vel_fast _⟩)
    (hm.map D.fast).growth (hf.map D.fast)

end Decay

theorem Arc.center_form (h : Arc D.ref univ X f) :
    (fun r => D.velCoord (X r)) = initial_integral (D.velCoord (X 0)) (fun r => D.velCoord (f r)) ∧
    (fun r => D.posCoord (X r)) = initial_integral (D.posCoord (X 0))
      (fun r => D.velCoord (X r)+D.posCoord (f r)) := by
  constructor
  · funext t
    exact (sub_eq_iff_eq_add'.mp ((h.vel (subset_univ (uIcc (0:ℝ) t))).sub_eq_integral
      right_mem_uIcc left_mem_uIcc))
  · funext t
    exact (sub_eq_iff_eq_add'.mp ((h.pos (subset_univ (uIcc (0:ℝ) t))).sub_eq_integral
      right_mem_uIcc left_mem_uIcc))

end Spectral
end HeatSelection.Switch
