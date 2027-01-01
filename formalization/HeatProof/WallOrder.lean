module

public import HeatProof.WellAmplitude

/-!
# Comparison with the defining function on the entire ball
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


def WallBound (x : H g) (C : ℝ) := ∀ᵐ ξ ∂dx g, |x ξ| ≤ C * wall g ξ

variable {x y f : H g} {C : ℝ}

def defining (g : Geometry) := field (wall g) (wall_smooth g).continuous

theorem defining_graph (hg : Allowed g) :
    ∃ k, Dirichlet (defining g) k ∧ ∀ᵐ ξ ∂dx g, k ξ ≤ -1 := by
  have hw : Dirichlet (defining g) (field (lap (wall g)) (lap_smooth (wall_smooth g)).continuous) :=
    by simpa only [mul_one,defining] using wall_dirichlet hg (φ := (1 : Space g → ℝ)) contDiff_const
  refine ⟨_,hw,?_⟩
  filter_upwards [field_ae (hf := (lap_smooth (wall_smooth g)).continuous)] with x he
  rw [he]
  simp only [lap,Finset.sum_apply,partial_wall,partial_smul (coord_smooth _),partial_coord,
    ↓reduceIte,Pi.smul_apply,smul_eq_mul,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  linarith only [show (1:ℝ) ≤ g.n by exact_mod_cast hg.1]

theorem wall_upper (hg : Allowed g) (hd : Dirichlet x (x-f)) (hc : 0 ≤ C)
    (hf : BoundedBy f C) : ∀ᵐ ξ ∂dx g, x ξ ≤ C * wall g ξ := by
  obtain ⟨k,hk,hk'⟩ := defining_graph hg
  have h := elliptic_le hg hd (hk.smul C) one_pos (by
    filter_upwards [hf,hk',Lp.coeFn_sub x f,Lp.coeFn_smul C k,Lp.coeFn_smul C (defining g),
      field_ae (hf := (wall_smooth g).continuous),dx_ae g]
      with ξ ha hb he hs hu hw hm
    rw [he,Pi.sub_apply,hs,hu,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,defining,hw]
    intro _
    linarith only [mul_le_mul_of_nonneg_left hb hc,mul_nonneg hc ((wall_pos hg).mpr hm).le,
      (abs_le.mp ha).2])
  filter_upwards [h,Lp.coeFn_smul C (defining g),field_ae (hf := (wall_smooth g).continuous)]
    with ξ hh hs he
  rwa [hs,Pi.smul_apply,smul_eq_mul,defining,he] at hh

theorem wall_bound (hg : Allowed g) (hd : Dirichlet x (x-f)) (hc : 0 ≤ C)
    (hf : BoundedBy f C) : WallBound x C := by
  have hn := hd.smul (-1)
  rw [neg_smul,neg_smul,one_smul,one_smul,neg_sub'] at hn
  have hf' : BoundedBy (-f) C := by
    filter_upwards [hf,Lp.coeFn_neg f] with ξ ha he
    rwa [he,Pi.neg_apply,abs_neg]
  have hl := wall_upper hg (f := -f) (x := -x) hn hc hf'
  filter_upwards [wall_upper hg hd hc hf,hl,Lp.coeFn_neg x] with ξ ha hb he
  rw [he,Pi.neg_apply] at hb
  exact abs_le.mpr ⟨neg_le.mp hb,ha⟩

theorem green_wall (hg : Allowed g) (hc : 0 ≤ C) (hf : BoundedBy f C) :
    WallBound (greenMap hg f) C := wall_bound hg (green_graph hg _) hc hf

theorem WallBound.bound (hx : WallBound x C) (hc : 0 ≤ C) :
    BoundedBy x (C*g.R^2) :=
  hx.mono fun _ h => h.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (sq_nonneg _)) hc)

end HeatSelection.Switch
