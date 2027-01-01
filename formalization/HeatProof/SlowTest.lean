module

public import HeatProof.TiltedBounds

/-!
# Strict heat subsolutions with arbitrarily small positive or negative exponent
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}


structure SlowTest (D : Datum g) (k : ℝ) where
  b : Bounds D
  x : H g
  p : H g
  f : H g
  j : H g
  gap : ℝ
  pos : 0 < gap
  state : Dirichlet x (x+k • x-f)
  price : Dirichlet p (p+(-k) • p-j)
  first : Between x b.c b.C
  last : Between p b.c b.C
  input : f ≤ inside D.hg p
  load : ∀ᵐ ξ ∂dx g, j ξ ≤ D.threshold*D.N ξ*x ξ-gap

theorem tilt_test (b : Bounds D) (hk : k ≠ 0) (hc : 0 < c)
    (he : Graph D.ref Z (k • Z+k^2 • (c • signs g-k • G)))
    (hx : Between Z.1 b.c b.C) (hp : Between Z.2 b.c b.C)
    (h₁ : BoundedBy (k • G.1) (c/2)) (h₂ : BoundedBy (k • G.2) (c/2)) :
    Nonempty (D.SlowTest k) := by
  let u := c • ones g-k • G.1
  let v := c • -ones g-k • G.2
  let f := inside D.hg Z.2-k^2 • u
  let j := D.threshold • D.mulN Z.1+k^2 • v
  refine ⟨⟨b,Z.1,Z.2,f,j,k^2*(c/2),mul_pos (sq_pos_of_ne_zero hk) (half_pos hc),
    ?_,?_,hx,hp,?_,?_⟩⟩
  · convert first_eq he using 1
    change _ = Z.1+(k • Z.1+k^2 • u)-inside D.hg Z.2
    unfold f
    abel
  · convert second_eq he using 1
    change _ = -(D.threshold • D.mulN Z.1)+Z.2-(k • Z.2+k^2 • v)
    rw [neg_smul]
    unfold j
    abel
  · refine sub_le_self _ ((Lp.coeFn_nonneg _).mp ?_)
    filter_upwards [h₁,ones_ae (g := g),Lp.coeFn_smul (k^2) u,
      Lp.coeFn_sub (c • ones g) (k • G.1),Lp.coeFn_smul c (ones g)] with ξ ha hb hd hs hr
    rw [hd,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    apply mul_nonneg (sq_nonneg _)
    rw [show u ξ = _ from hs,Pi.sub_apply,hr,Pi.smul_apply,smul_eq_mul,hb]
    linarith only [hc,(abs_le.mp ha).2]
  filter_upwards [h₂,ones_ae (g := g),Lp.coeFn_neg (ones g),Lp.coeFn_smul (k^2) v,
    Lp.coeFn_sub (c • -ones g) (k • G.2),Lp.coeFn_smul c (-ones g),
    Lp.coeFn_add (D.threshold • D.mulN Z.1) (k^2 • v),Lp.coeFn_smul D.threshold (D.mulN Z.1),
    D.mulN_ae Z.1] with ξ ha hb hn hd hs hr hj ht hm
  rw [show j ξ = _ from hj,Pi.add_apply,ht,Pi.smul_apply,smul_eq_mul,hm,hd,
    Pi.smul_apply,smul_eq_mul,show v ξ = _ from hs,Pi.sub_apply,hr,Pi.smul_apply,
    smul_eq_mul,hn,Pi.neg_apply,hb]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp ha).1 (sq_nonneg k)]

theorem has_slow_test (D : Datum g) :
    ∀ᶠ k : ℝ in 𝓝 0, k ≠ 0 → Nonempty (D.SlowTest k) := by
  obtain ⟨b⟩ := D.bounds
  obtain ⟨c,G,hc,hG,h₁,h₂⟩ := D.second_correction
  obtain ⟨ha,hb⟩ := ref_cap hG
  filter_upwards [D.tilt_small b h₁ h₂,perturb_small hc ha,perturb_small hc hb] with k ht hx hp
  exact fun hk => tilt_test b hk hc (tilt_graph hG k) ht.1 ht.2 hx hp

end Datum
end HeatSelection.Switch
