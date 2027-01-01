module

public import HeatProof.WholeStability

/-!
# The invariant graph over the reference central plane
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


abbrev Phase := ℝ × ℝ

def coords (D : Datum g) : E g →L[ℝ] Phase := D.posCoord.prod D.velCoord
def embed (D : Datum g) : Phase →L[ℝ] E g :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight D.axisPair +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight D.conjugate

theorem coords_eq (D : Datum g) (x : E g) : coords D x = (D.posCoord x,D.velCoord x) := rfl
theorem embed_eq (D : Datum g) (x : Phase) : embed D x = plane D x.1 x.2 := rfl

@[simp] theorem coords_embed (D : Datum g) (x : Phase) : coords D (embed D x) = x := by
  simp [coords_eq,embed_eq]

theorem embed_coords (D : Datum g) (x : E g) : embed D (coords D x) = D.center x := rfl

theorem coordinates_le (D : Datum g) (x : E g) :
    ‖coords D x‖ ≤ R ↔ ‖D.posCoord x‖ ≤ R ∧ ‖D.velCoord x‖ ≤ R := max_le_iff

theorem Arc.stationary {x y : E g} (h : Graph V x (-y)) :
    Arc V S (fun _ => x) (fun _ => y) := by
  refine ⟨continuousOn_const,continuousOn_const,?_⟩
  intro s t _ _
  simpa only [intervalIntegral.integral_const,sub_self,zero_sub,smul_neg] using h.smul (t-s)

theorem Growth.constant {B : Type} [NormedAddCommGroup B] {δ : ℝ}
    (hδ : 0 ≤ δ) (x : B) : Growth δ (fun _ => x) :=
  ⟨‖x‖,norm_nonneg _,fun t => le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp_iff.mpr (mul_nonneg hδ (abs_nonneg t)))⟩

structure Sheet {D : Datum g} (d : Decay D) (δ L : ℝ) where
  field : E g → E g
  zero : field 0 = 0
  lip : ∀ x y, ‖field x-field y‖ ≤ L*‖x-y‖
  nonneg : 0 ≤ L
  pos : 0 < δ
  rate : δ ≤ d.k
  small : d.coeff δ * L ≤ 1/2

namespace Sheet
variable {d : Decay D} {δ L : ℝ} (P : Sheet d δ L) {x y : Phase}

theorem cont : Continuous P.field :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L,P.nonneg⟩) (f := P.field) (by
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact P.lip x y)).continuous

def Entire (X : ℝ → E g) := Arc D.ref univ X (P.field ∘ X) ∧ Growth δ X

theorem unique (h : P.Entire X) (j : P.Entire Y)
    (hc : coords D (X 0) = coords D (Y 0)) : X = Y :=
  d.determined P.pos P.rate P.nonneg P.small h.1 h.2 j.1 j.2
    (congrArg Prod.fst hc) (congrArg Prod.snd hc) (fun t => P.lip (X t) (Y t))

theorem exists_path (x : Phase) : ∃ X, P.Entire X ∧ coords D (X 0) = x := by
  obtain ⟨X,hX,hg,hq,hv⟩ := d.weighted_map (G := fun _ => P.field) P.pos P.rate
    P.nonneg (P.small.trans_lt (by norm_num)) (fun _ h => P.cont.comp h)
    (Growth.constant P.pos.le _) (fun _ => P.lip) x.1 x.2
  exact ⟨X,⟨hX,hg⟩,Prod.ext hq hv⟩

def path (x : Phase) : ℝ → E g := (P.exists_path x).choose
def lift (x : Phase) : E g := P.path x 0

theorem entire (x : Phase) : P.Entire (P.path x) := (P.exists_path x).choose_spec.1
@[simp] theorem project (x : Phase) : coords D (P.lift x) = x := (P.exists_path x).choose_spec.2

theorem invariant (h : P.Entire X) (t : ℝ) : P.path (coords D (X t)) = fun r => X (t+r) :=
  P.unique (P.entire _) ⟨h.1.translate t,h.2.shift P.pos.le _⟩ (by
    rw [add_zero];exact P.project _)

theorem on_sheet (h : P.Entire X) (t : ℝ) : P.lift (coords D (X t)) = X t := by
  simp only [lift,P.invariant h t,add_zero]

theorem stationary {x : E g} (h : Graph D.ref x (-P.field x)) :
    P.lift (coords D x) = x :=
  P.on_sheet (X := fun _ => x) ⟨Arc.stationary h,Growth.constant P.pos.le _⟩ 0

end Sheet

end Spectral
end HeatSelection.Switch
