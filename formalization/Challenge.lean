module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Global selection for internally controlled semilinear heat flow

Statement candidates for Haibo Lu, *Global selection and switching times for semilinear
heat control with several steady optima*, Theorems 1.1–1.4, public revision
79be55566faae59d772fb024c62332b99dce821c. All four theorem bodies are holes.

The spatial unknowns are a.e. classes. Control paths are representatives modulo a.e.
equality in time. State paths have values at every time on the closed interval.
No evolution, optimality system or estimate is supplied as an axiom.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped Classical ContDiff ENNReal Topology

set_option autoImplicit false

namespace HeatSelection

/-! ## The domain, spaces and data in (1.1)–(1.2) -/

/-- Dimension, actuator radius and domain radius. -/
structure Geometry where
  n : ℕ
  r : ℝ
  R : ℝ

/-- The range of dimensions and the strict nesting of the two balls. -/
def Allowed (g : Geometry) : Prop :=
  1 ≤ g.n ∧ g.n ≤ 3 ∧ 0 < g.r ∧ g.r < g.R

/-- The ambient real Euclidean space with its Euclidean norm. -/
abbrev Space (g : Geometry) := EuclideanSpace ℝ (Fin g.n)

/-- The open state domain Ω. -/
def domain (g : Geometry) : Set (Space g) := Metric.ball 0 g.R

/-- The open actuation domain ω. -/
def actuator (g : Geometry) : Set (Space g) := Metric.ball 0 g.r

/-- Observation on D includes the inner interface. -/
def exterior (g : Geometry) : Set (Space g) := domain g \ actuator g

/-- Support region for the smooth functions in the two constructions. -/
def annulus (g : Geometry) : Set (Space g) := domain g \ Metric.closedBall 0 g.r

/-- Spatial volume on Ω. -/
def dx (g : Geometry) : Measure (Space g) := volume.restrict (domain g)

/-- Spatial volume on ω. -/
def du (g : Geometry) : Measure (Space g) := volume.restrict (actuator g)

/-- Spatial volume on D. -/
def dz (g : Geometry) : Measure (Space g) := volume.restrict (exterior g)

/-- Time integration on a segment. Its endpoints have zero measure. -/
def dt (l r : ℝ) : Measure ℝ := volume.restrict (Icc l r)

/-- Real state Hilbert space. -/
abbrev H (g : Geometry) : Type := Lp ℝ 2 (dx g)

/-- Real actuator Hilbert space. -/
abbrev U (g : Geometry) : Type := Lp ℝ 2 (du g)

/-- State or adjoint path. Values outside its stated interval are immaterial. -/
abbrev Path (g : Geometry) := ℝ → H g

/-- A time representative of the distributed control. -/
abbrev Input (g : Geometry) := ℝ → U g

/-- One fixed tracking problem. Only the restriction of z to D enters it. -/
structure Problem (g : Geometry) where
  β : ℝ
  f : ℝ → ℝ
  z : Space g → ℝ

variable {g : Geometry}

/-- Standing assumptions, with no growth restriction on the reaction. -/
def Model (P : Problem g) : Prop :=
  Allowed g ∧ 0 < P.β ∧ ContDiff ℝ 3 P.f ∧ Monotone P.f ∧ P.f 0 = 0 ∧
    MemLp P.z ∞ (dz g)

/-- Closed spatial L∞ ball, within H. -/
def BoundedBy (x : H g) (R : ℝ) : Prop :=
  ∀ᵐ ξ ∂dx g, |x ξ| ≤ R

/-! ## The Dirichlet graph over the reals and its complexification -/

variable {𝕜 : Type} [RCLike 𝕜]

/-- A globally smooth function with compact support contained in the indicated open set. -/
def Test (O : Set (Space g)) (φ : Space g → 𝕜) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O

/-- Coordinate derivative of a smooth test in the real base variables. -/
def partialAt (i : Fin g.n) (φ : Space g → 𝕜) (ξ : Space g) : 𝕜 :=
  fderiv ℝ φ ξ (EuclideanSpace.single i (1 : ℝ))

/-- Weak spatial derivative on Ω, tested against real scalar functions. -/
def WeakD (i : Fin g.n) (v w : Lp 𝕜 2 (dx g)) : Prop :=
  ∀ φ : Space g → ℝ, Test (domain g) φ →
    (∫ ξ, φ ξ • w ξ ∂dx g) = -(∫ ξ, partialAt i φ ξ • v ξ ∂dx g)

/-- The gradient and zero trace via H¹ approximation by interior tests.
Only the value and the first derivatives enter this closure. -/
def ZeroTrace (v : Lp 𝕜 2 (dx g)) (G : Fin g.n → Lp 𝕜 2 (dx g)) : Prop :=
  (∀ i, WeakD i v (G i)) ∧
  ∃ φ : ℕ → Space g → 𝕜, (∀ k, Test (domain g) (φ k)) ∧
    Tendsto (fun k => eLpNorm (fun ξ => φ k ξ - v ξ) 2 (dx g)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun k => eLpNorm (fun ξ => partialAt i (φ k) ξ - G i ξ) 2 (dx g))
      atTop (𝓝 0)

/-- The graph h = Δv with v in H²(Ω) ∩ H¹₀(Ω). All weak second partials are in L². -/
def Dirichlet (v h : Lp 𝕜 2 (dx g)) : Prop :=
  ∃ (G : Fin g.n → Lp 𝕜 2 (dx g)) (D : Fin g.n → Fin g.n → Lp 𝕜 2 (dx g)),
    ZeroTrace v G ∧ (∀ i j, WeakD j (G i) (D i j)) ∧ h = ∑ i, D i i

/-- Time derivative v and spatial Laplacian h on [s,T].
The primitive identity is in the state Hilbert space at every time. -/
def Derivatives (s T : ℝ) (y v h : Path g) : Prop :=
  MemLp v 2 (dt s T) ∧ MemLp h 2 (dt s T) ∧
  (∀ t ∈ Icc s T, y t = y s + ∫ τ, v τ ∂dt s t) ∧
  ∀ᵐ t ∂dt s T, Dirichlet (y t) (h t)

/-- Admissible controlled heat equation. The strong equation holds on each
positive-time interval (§2.1). At zero only the H trace is prescribed. -/
def Heat (P : Problem g) (T : ℝ) (x : H g) (u : Input g) (y : Path g) : Prop :=
  0 ≤ T ∧ MemLp u 2 (dt 0 T) ∧ ContinuousOn y (Icc 0 T) ∧ y 0 = x ∧
  ∀ s : ℝ, 0 < s → s < T →
    ∃ v h F : Path g, Derivatives s T y v h ∧ MemLp F 2 (dt s T) ∧
      ∀ᵐ t ∂dt s T, ∀ᵐ ξ ∂dx g,
        F t ξ = P.f (y t ξ) ∧
        v t ξ - h t ξ + F t ξ = (actuator g).indicator (fun q => u t q) ξ

/-- All steady solutions, before optimizing. -/
def Steady (P : Problem g) (a : H g) (b : U g) : Prop :=
  ∃ h : H g, Dirichlet a h ∧ ∀ᵐ ξ ∂dx g,
    -h ξ + P.f (a ξ) = (actuator g).indicator (fun q => b q) ξ

/-! ## Global costs and minimizers -/

/-- Observation residual a.e. on D. -/
def residual (P : Problem g) (y : H g) (ξ : Space g) : ℝ := y ξ - P.z ξ

/-- The instantaneous cost ℓ, with the state observed only on D. -/
def running (P : Problem g) (y : H g) (u : U g) : ℝ :=
  ‖u‖ ^ 2 / 2 + P.β / 2 * ∫ ξ, (residual P y ξ) ^ 2 ∂dz g

/-- Total cost J on a feasible path. The terminal state is free. -/
def cost (P : Problem g) (T : ℝ) (u : Input g) (y : Path g) : ℝ :=
  ∫ t, running P (y t) (u t) ∂dt 0 T

/-- Attainable costs at a fixed horizon and prescribed initial state. -/
def costs (P : Problem g) (T : ℝ) (x : H g) : Set ℝ :=
  {c | ∃ u y, Heat P T x u y ∧ c = cost P T u y}

/-- V_T(x). Attainment for nonnegative T is part of the first target. -/
def value (P : Problem g) (T : ℝ) (x : H g) : ℝ := sInf (costs P T x)

/-- A global minimum over every admissible competing control and state. -/
def Optimal (P : Problem g) (T : ℝ) (x : H g) (u : Input g) (y : Path g) : Prop :=
  Heat P T x u y ∧ ∀ v z, Heat P T x v z → cost P T u y ≤ cost P T v z

/-- Costs of all stationary pairs. -/
def steadyCosts (P : Problem g) : Set ℝ :=
  {c | ∃ a b, Steady P a b ∧ c = running P a b}

/-- Minimum cost of steady operation. -/
def m (P : Problem g) : ℝ := sInf (steadyCosts P)

/-- S, in state, input order. -/
def optima (P : Problem g) : Set (H g × U g) :=
  {q | Steady P q.1 q.2 ∧ ∀ a b, Steady P a b → running P q.1 q.2 ≤ running P a b}

/-- S_y, the states of all globally minimizing stationary pairs. -/
def wells (P : Problem g) : Set (H g) := Prod.fst '' optima P

/-- A period of a repeated L² input and its response. Only state values must match. -/
def Loop (P : Problem g) (L : ℝ) (u : Input g) (y : Path g) : Prop :=
  0 < L ∧ Heat P L (y 0) u y ∧ y L = y 0

/-- Means over every positive real period. -/
def means (P : Problem g) : Set ℝ :=
  {c | ∃ L u y, Loop P L u y ∧ c = cost P L u y / L}

/-- Best periodic mean ρ, with no requirement that the infimum be attained. -/
def rho (P : Problem g) : ℝ := sInf (means P)

/-- Essential §2.1 assertions. These are conclusions within Theorem 1.1.
They rule out lost controls, empty comparisons and nonintegrable costs. -/
def WellPosed (P : Problem g) : Prop :=
  (∀ a : H g, Integrable (fun ξ => (residual P a ξ) ^ 2) (dz g)) ∧
  (∀ T : ℝ, 0 ≤ T → ∀ x : H g,
    (∀ u : Input g, MemLp u 2 (dt 0 T) →
      ∃ y, Heat P T x u y ∧ ∀ z, Heat P T x u z → EqOn z y (Icc 0 T)) ∧
    (∀ u y, Heat P T x u y → Integrable (fun t => running P (y t) (u t)) (dt 0 T)) ∧
    (∃ u y, Optimal P T x u y ∧ cost P T u y = value P T x)) ∧
  (∀ b : U g, ∃! a, Steady P a b) ∧
  (∀ a b c, Steady P a b → Steady P a c → b = c) ∧
  IsLeast (steadyCosts P) (m P) ∧ (wells P).Nonempty ∧ IsCompact (wells P) ∧
  (∀ L : ℝ, 0 < L → ∀ u : Input g, MemLp u 2 (dt 0 L) →
    ∃ y, Loop P L u y ∧ ∀ z, Loop P L u z → EqOn z y (Icc 0 L)) ∧
  (means P).Nonempty ∧ IsGLB (means P) (rho P) ∧ rho P ≤ m P

/-! ## Critical states, directed costs and the first target -/

/-- Arbitrary phases of actual loops with period at least one and vanishing
total excess over ρ times the period. The period need not diverge. -/
def critical (P : Problem g) : Set (H g) :=
  {a | ∃ (L τ : ℕ → ℝ) (u : ℕ → Input g) (y : ℕ → Path g),
    (∀ j, 1 ≤ L j ∧ Loop P (L j) (u j) (y j) ∧ τ j ∈ Icc 0 (L j)) ∧
    Tendsto (fun j => cost P (L j) (u j) (y j) - rho P * L j) atTop (𝓝 0) ∧
    Tendsto (fun j => y j (τ j)) atTop (𝓝 a)}

/-- Inner infimum in (1.3). The start is exact, the arrival is approximate.
An empty infimum in EReal is +∞. Duration zero is allowed. -/
def arrival (P : Problem g) (x b : H g) (η : ℝ) : EReal :=
  sInf {c | ∃ T u y, Heat P T x u y ∧ ‖y T - b‖ < η ∧
    c = ((cost P T u y - rho P * T : ℝ) : EReal)}

/-- The directed cost d. Shrinking the arrival ball increases its infimum. -/
def d (P : Problem g) (x b : H g) : EReal :=
  ⨆ η : ℝ, ⨆ _ : 0 < η, arrival P x b η

/-- The free exit price e includes the option to stop at once. -/
def e (P : Problem g) (b : H g) : EReal :=
  sInf {c | ∃ T : ℝ, 0 ≤ T ∧ c = ((value P T b - rho P * T : ℝ) : EReal)}

/-- W is real and the minimum over the critical set is achieved at every x. -/
def IsCorrection (P : Problem g) (W : H g → ℝ) : Prop :=
  (∀ a ∈ critical P, e P a = (W a : EReal) ∧ ∀ x, ∃ r : ℝ, d P x a = (r : EReal)) ∧
  ∀ x, IsLeast ((fun a => d P x a + e P a) '' critical P) (W x : EReal)

/-- Critical states affordable with total error δ. Taking δ = 0 gives I(x). -/
def active (P : Problem g) (W : H g → ℝ) (x : H g) (δ : ℝ) : Set (H g) :=
  {a | a ∈ critical P ∧ d P x a + e P a ≤ ((W x + δ : ℝ) : EReal)}

/-- Time outside the open η-tube, also for the empty closed set. -/
def outside (K : Set (H g)) (η s t : ℝ) (y : Path g) : ℝ :=
  volume.real {r ∈ Icc s t | ∀ a ∈ K, η ≤ dist (y r) a}

/-- Sequence and tube first, bound second. The eventual ε inequalities
express limsup of the total suboptimality gap at most δ. -/
def BoundedTime (P : Problem g) (x : H g) (δ : ℝ) (K : Set (H g)) : Prop :=
  ∀ (T : ℕ → ℝ) (u : ℕ → Input g) (y : ℕ → Path g),
    Tendsto T atTop atTop → (∀ j, Heat P (T j) x (u j) (y j)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      cost P (T j) (u j) (y j) - value P (T j) x ≤ δ + ε) →
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, ∀ j, outside K η 0 (T j) (y j) ≤ B

/-- Uniform fraction on every sufficiently long subinterval, for a fixed
H-ball and upper bound on total error. -/
def Away (P : Problem g) : Prop :=
  ∀ R E : ℝ, 0 ≤ R → 0 ≤ E →
    ∃ η c L : ℝ, 0 < η ∧ 0 < c ∧ 0 < L ∧
    ∀ (T : ℝ) (x : H g) (u : Input g) (y : Path g), ‖x‖ ≤ R → Heat P T x u y →
      cost P T u y - value P T x ≤ E →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → L ≤ t - s →
        c * (t - s) ≤ outside (wells P) η s t y

/-- Theorem 1.1, global selection and the well-posedness it uses. No finiteness
of S is assumed. Convergence and Lipschitz bounds are on entire H-balls. -/
theorem theorem_1_1 (P : Problem g) (h : Model P) :
    WellPosed P ∧ (critical P).Nonempty ∧ IsCompact (critical P) ∧
    (∃ W : H g → ℝ, IsCorrection P W ∧
      (∀ R : ℝ, 0 ≤ R →
        TendstoUniformlyOn (fun T x => value P T x - rho P * T) W atTop
          (Metric.closedBall 0 R) ∧
        ∃ L, LipschitzOnWith L W (Metric.closedBall 0 R)) ∧
      ∀ (x : H g) (δ : ℝ), 0 ≤ δ → ∀ K : Set (H g), IsClosed K →
        (active P W x δ ⊆ K ↔ BoundedTime P x δ K)) ∧
    (rho P < m P → Away P) := by
  -- Candidate only. The global selection and PDE proofs are open.
  sorry

/-! ## Adjoint, strict frequency test and one-well estimates -/

/-- Right side of the adjoint on Ω, extended by zero from D. -/
def source (P : Problem g) (y : H g) (ξ : Space g) : ℝ :=
  P.β * (exterior g).indicator (residual P y) ξ

/-- Dirichlet adjoint at a stationary state. -/
def SteadyAdjoint (P : Problem g) (a p : H g) : Prop :=
  ∃ h : H g, Dirichlet p h ∧ ∀ᵐ ξ ∂dx g,
    -h ξ + deriv P.f (a ξ) * p ξ = source P a ξ

/-- The actual steady triple, using the minimizing pair and its adjoint. -/
def Triple (P : Problem g) (a : H g) (b : U g) (p : H g) : Prop :=
  (a, b) ∈ optima P ∧ SteadyAdjoint P a p ∧ ∀ᵐ ξ ∂du g, b ξ = -p ξ

/-- Backward adjoint with zero terminal value for a bounded optimal state. -/
def Adjoint (P : Problem g) (T : ℝ) (y p : Path g) : Prop :=
  ContinuousOn p (Icc 0 T) ∧ p T = 0 ∧
  ∃ v h : Path g, Derivatives 0 T p v h ∧
    ∀ᵐ t ∂dt 0 T, ∀ᵐ ξ ∂dx g,
      -v t ξ - h t ξ + deriv P.f (y t ξ) * p t ξ = source P (y t) ξ

/-- Time-dependent bounded controls used to evaluate pointwise estimates. -/
abbrev Representative (g : Geometry) : Type := ℝ → Lp ℝ ∞ (du g)

/-- A single continuous representative over the closed horizon.
It represents the original input a.e. and equals −B* p at every time. -/
def Represents (T : ℝ) (u : Input g) (p : Path g) (w : Representative g) : Prop :=
  ContinuousOn w (Icc 0 T) ∧
  (∀ᵐ t ∂dt 0 T, ∀ᵐ ξ ∂du g, w t ξ = u t ξ) ∧
  ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂du g, w t ξ = -p t ξ

/-- Complexified state space. -/
abbrev HC (g : Geometry) : Type := Lp ℂ 2 (dx g)

/-- Complexified actuator space. -/
abbrev UC (g : Geometry) : Type := Lp ℂ 2 (du g)

/-- The real multiplication coefficient M_a in (1.5). -/
def multiplier (P : Problem g) (a p : H g) (ξ : Space g) : ℝ :=
  (exterior g).indicator (fun _ => P.β) ξ - deriv (deriv P.f) (a ξ) * p ξ

/-- The graph of K_a(ν) on the complex input space, with real frequency ν. -/
def Resolvent (P : Problem g) (a : H g) (ν : ℝ) (v : UC g) (w : HC g) : Prop :=
  ∃ h : HC g, Dirichlet w h ∧ ∀ᵐ ξ ∂dx g,
    -h ξ + (Complex.ofReal (deriv P.f (a ξ)) + Complex.I * (ν : ℂ)) * w ξ =
      (actuator g).indicator (fun q => v q) ξ

/-- The strict test (1.5), written as a quadratic form. One gap works for
every frequency and input, with a uniquely solved resolvent equation. -/
def StrictFrequency (P : Problem g) (a : H g) : Prop :=
  ∃ p : H g, SteadyAdjoint P a p ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (ν : ℝ) (v : UC g), ∃ w : HC g,
      Resolvent P a ν v w ∧ (∀ z, Resolvent P a ν v z → z = w) ∧
      Integrable (fun ξ => multiplier P a p ξ * ‖w ξ‖ ^ 2) (dx g) ∧
      c * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 + ∫ ξ, multiplier P a p ξ * ‖w ξ‖ ^ 2 ∂dx g

/-- Both global tests. The score inequality is directed, with both orders tested. -/
def GlobalTests (P : Problem g) : Prop :=
  (rho P = m P ∧ critical P = wells P) ∧
  ∀ a ∈ wells P, ∀ b ∈ wells P, a ≠ b → e P a < d P a b + e P b

/-- The conjunction of (i), (ii) and (iii) in Theorem 1.2. -/
def AllTests (P : Problem g) : Prop :=
  GlobalTests P ∧ ∀ a ∈ wells P, StrictFrequency P a

/-- Two temporal end layers relative to the current interval. -/
def layers (K μ l r t : ℝ) : ℝ :=
  K * (Real.exp (-μ * (t - l)) + Real.exp (-μ * (r - t)))

/-- Estimate (1.6) at one fixed well on one closed segment.
The three essential suprema are taken separately. -/
def Residence (P : Problem g) (a : H g) (K μ l r : ℝ)
    (y : Path g) (w : Representative g) (p : Path g) : Prop :=
  ∃ b q, Triple P a b q ∧ ∀ t ∈ Icc l r,
    eLpNorm (fun ξ => y t ξ - a ξ) ∞ (dx g) +
    eLpNorm (fun ξ => w t ξ - b ξ) ∞ (du g) +
    eLpNorm (fun ξ => p t ξ - q ξ) ∞ (dx g) ≤ ENNReal.ofReal (layers K μ l r t)

/-- On a full horizon, with the free-end adjoint and representative of this input. -/
def AtWell (P : Problem g) (T : ℝ) (u : Input g) (y : Path g) (a : H g) (K μ : ℝ) : Prop :=
  ∃ p w, Adjoint P T y p ∧ Represents T u p w ∧ Residence P a K μ 0 T y w p

/-- Uniform one-well property. The well may depend on the particular minimizer. -/
def OneWell (P : Problem g) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧
    ∀ T : ℝ, 0 < T → ∀ x : H g, BoundedBy x R →
      ∀ u y, Optimal P T x u y → ∃ a ∈ wells P, AtWell P T u y a K μ

/-- The uniform exponential estimate for the H-distance to the set of wells. -/
def ExponentialDistance (P : Problem g) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧
    ∀ T : ℝ, 0 < T → ∀ x : H g, BoundedBy x R →
      ∀ u y, Optimal P T x u y → ∀ t ∈ Icc 0 T,
        Metric.infDist (y t) (wells P) ≤ layers K μ 0 T t

/-- Uniform qualitative convergence when both temporal margins diverge. -/
def InteriorDistance (P : Problem g) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 < L ∧
    ∀ T : ℝ, 0 < T → ∀ x : H g, BoundedBy x R →
      ∀ u y, Optimal P T x u y → ∀ t ∈ Icc 0 T, L ≤ min t (T - t) →
        Metric.infDist (y t) (wells P) < η

/-- Theorem 1.2. Finiteness is imposed on the set of global steady pairs.
The two exponential equivalences and the qualitative one have different tests. -/
theorem theorem_1_2 (P : Problem g) (h : Model P) (hS : (optima P).Finite) :
    (OneWell P ↔ AllTests P) ∧
    (ExponentialDistance P ↔ AllTests P) ∧
    (InteriorDistance P ↔ GlobalTests P) := by
  -- Candidate only. Both directions of all three equivalences are open.
  sorry

/-! ## Actual nearest spectrum of (1.8) -/

/-- Complexified state and negative adjoint deviations. -/
abbrev Phase (g : Geometry) := HC g × HC g

/-- The graph Y = (ℋ_a − sI)X. Both diagonal domains are the Dirichlet domain.
The upper off-diagonal entry is extension after restriction to ω. -/
def Shift (P : Problem g) (a p : H g) (s : ℂ) (X Y : Phase g) : Prop :=
  ∃ h k : HC g, Dirichlet X.1 h ∧ Dirichlet X.2 k ∧ ∀ᵐ ξ ∂dx g,
    let V := Complex.ofReal (deriv P.f (a ξ))
    Y.1 ξ = h ξ - V * X.1 ξ + (actuator g).indicator (fun q => X.2 q) ξ - s * X.1 ξ ∧
    Y.2 ξ = Complex.ofReal (multiplier P a p ξ) * X.1 ξ - k ξ + V * X.2 ξ - s * X.2 ξ

/-- Resolvent set membership requires a bounded, everywhere-defined inverse. -/
def Regular (P : Problem g) (a p : H g) (s : ℂ) : Prop :=
  ∃ R : Phase g →L[ℂ] Phase g, ∀ X Y, Shift P a p s X Y ↔ X = R Y

/-- Algebraically simple spectral point. The shift is zero on the eigenline
and boundedly invertible on the complementary hyperplane (reduced inverse R).
This specifies the rank-one pole in §13.1 and excludes Jordan chains. -/
def SimplePole (P : Problem g) (a p : H g) (s : ℂ) : Prop :=
  ∃ (v : Phase g) (φ : Phase g →L[ℂ] ℂ) (R : Phase g →L[ℂ] Phase g),
    v ≠ 0 ∧ φ v = 1 ∧ Shift P a p s v 0 ∧ R v = 0 ∧ (∀ Y, φ (R Y) = 0) ∧
    ∀ X Y, Shift P a p s X Y ↔ φ Y = 0 ∧ X = φ X • v + R Y

/-- Exactly two simple real spectral points nearest the imaginary axis,
with the rest of a wider strip in the resolvent set. -/
def Nearest (P : Problem g) (a : H g) (rate : ℝ) : Prop :=
  0 < rate ∧ ∃ p : H g, SteadyAdjoint P a p ∧
    SimplePole P a p (rate : ℂ) ∧ SimplePole P a p (-(rate : ℂ)) ∧
    ∃ b : ℝ, rate < b ∧ ∀ s : ℂ, |s.re| ≤ b → s ≠ (rate : ℂ) →
      s ≠ -(rate : ℂ) → Regular P a p s

/-! ## The fixed-target construction and the two regimes in Theorem 1.3 -/

/-- The exact reaction and smooth target (1.9), restricted by the observation.
The target is fixed independently of the initial state and horizon. -/
def family (g : Geometry) (N : Space g → ℝ) (ε β Λ : ℝ) : Problem g where
  β := β
  f := fun s => s + ε * (Real.sqrt (1 + s ^ 2) - 1)
  z := fun ξ => -(Λ / (β * ε)) * (-Laplacian.laplacian N ξ + N ξ)

/-- Strict interior negativity of the continuous zero-boundary representative. -/
def Negative (a : H g) : Prop :=
  ∃ A : Space g → ℝ, ContinuousOn A (closure (domain g)) ∧
    (∀ᵐ ξ ∂dx g, A ξ = a ξ) ∧ (∀ ξ ∈ frontier (domain g), A ξ = 0) ∧
    ∀ ξ ∈ domain g, A ξ < 0

/-- The choices for one parameter pair. No analytical property is built into this type. -/
structure Tuning (g : Geometry) where
  Λ : ℝ
  a : H g
  lambdaA : ℝ
  lambdaZero : ℝ

/-- Assertions of part (i), including the strict inequality in the reverse direction. -/
def TwoWells (P : Problem g) (K₀ : ℝ) (q : Tuning g) : Prop :=
  Model P ∧ 0 < q.Λ ∧ q.a ≠ 0 ∧ Negative q.a ∧
  (∃ k : ℝ, 0 ≤ k ∧ k < K₀ ∧ BoundedBy q.a k) ∧
  wells P = {q.a, 0} ∧ (∃ b : U g, optima P = {(q.a, b), (0, 0)}) ∧
  StrictFrequency P q.a ∧ StrictFrequency P 0 ∧
  Nearest P q.a q.lambdaA ∧ Nearest P 0 q.lambdaZero ∧
  rho P = m P ∧ critical P = {q.a, 0} ∧
  d P q.a 0 + e P 0 = e P q.a ∧ e P 0 < d P 0 q.a + e P q.a

/-- Eventual uniqueness of the global minimizer for this fixed datum.
Control equality is a.e. in time, state equality holds on the whole closed interval. -/
def EventuallyUnique (P : Problem g) (x : H g) : Prop :=
  ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    ∃ u y, Optimal P T x u y ∧
      ∀ v z, Optimal P T x v z → v =ᵐ[dt 0 T] u ∧ EqOn z y (Icc 0 T)

/-- Attainment (1.10) by a single infinite trajectory, admissible on all prefixes. -/
def Attains (P : Problem g) (x : H g) : Prop :=
  ∃ (u : Input g) (y : Path g) (r : ℝ), d P x 0 = (r : EReal) ∧
    (∀ T : ℝ, 0 ≤ T → Heat P T x u y) ∧ Tendsto y atTop (𝓝 0) ∧
    Tendsto (fun t => cost P t u y - m P * t) atTop (𝓝 r)

/-- One residence at zero, for all horizons and all optimizers at the fixed x. -/
def StaysAtZero (P : Problem g) (x : H g) : Prop :=
  ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧
    ∀ T : ℝ, 0 < T → ∀ u y, Optimal P T x u y → AtWell P T u y 0 K μ

/-- The first residence fraction in (1.11). -/
def share (q : Tuning g) (ι : ℕ) : ℝ := q.lambdaZero / (q.lambdaZero + (ι : ℝ) * q.lambdaA)

/-- Compulsory switching. One choice of index and constants works for every
long enough horizon and every exact optimum from this x. Both intervals use
the same adjoint and input representative, with end layers at the cut. -/
def Switches (P : Problem g) (x : H g) (q : Tuning g) (ι : ℕ) : Prop :=
  (ι = 1 ∨ ι = 2) ∧ 0 < share q ι ∧ share q ι < 1 ∧
  ∃ K μ B T₀ : ℝ, 0 < K ∧ 0 < μ ∧ 0 ≤ B ∧ 0 < T₀ ∧
    ∀ T : ℝ, T₀ ≤ T → ∀ u y, Optimal P T x u y →
      ∃ (s : ℝ) (p : Path g) (w : Representative g),
        0 < s ∧ s < T ∧ |s - share q ι * T| ≤ B ∧
        Adjoint P T y p ∧ Represents T u p w ∧
        Residence P q.a K μ 0 s y w p ∧ Residence P 0 K μ s T y w p

/-- Spatial average, using the actual volume of Ω. -/
def mean (x : H g) : ℝ := (∫ ξ, x ξ ∂dx g) / (dx g).real univ

/-- Domain of the graphs in §16, with the larger bound on centered data. -/
def centered (g : Geometry) (K₀ : ℝ) : Set (H g) :=
  {ξ | mean ξ = 0 ∧ BoundedBy ξ (2 * K₀)}

/-- Common H-Lipschitz bound and two-sided graph separation. -/
def Graphs (K₀ ε c C : ℝ) (lower upper : H g → ℝ) : Prop :=
  ∀ ξ ∈ centered g K₀,
    lower ξ < upper ξ ∧ c * ε ≤ upper ξ - lower ξ ∧ upper ξ - lower ξ ≤ C * ε ∧
    ∀ ζ ∈ centered g K₀,
      |lower ξ - lower ζ| ≤ C * ‖ξ - ζ‖ ∧ |upper ξ - upper ζ| ≤ C * ‖ξ - ζ‖

/-- Meaning of a single residence exponent in the paragraph after Theorem 1.3.
The leading correction at that rate is nonzero (§16, last three rows). -/
def SingleRate (P : Problem g) (W : H g → ℝ) (x : H g) (rate : ℝ) : Prop :=
  ∃ C : ℝ, C ≠ 0 ∧
    Tendsto (fun T => (value P T x - m P * T - W x) * Real.exp (rate * T)) atTop (𝓝 C)

/-- Part (ii) at a fixed datum x. The two real arguments are the thresholds
evaluated at the centered datum. The lower graph includes the tie, the upper
one identifies the doubled exponent during a single residence. -/
def Regimes (P : Problem g) (W : H g → ℝ) (q : Tuning g)
    (x : H g) (lo hi : ℝ) : Prop :=
  let s := mean x
  let left := d P x 0 + (W 0 : EReal)
  let right := d P x q.a + (W q.a : EReal)
  EventuallyUnique P x ∧ (W x : EReal) = left ∧ left ≤ right ∧
  (left < right ↔ Attains P x) ∧ (left = right ↔ s ≤ lo) ∧
  (left < right → StaysAtZero P x ∧
    SingleRate P W x (if s = hi then 2 * q.lambdaZero else q.lambdaZero)) ∧
  (left = right → ∃ ι : ℕ, (ι = 1 ↔ s < lo) ∧ (ι = 2 ↔ s = lo) ∧ Switches P x q ι) ∧
  (x = q.a → s = lo) ∧ (x = 0 → s = hi)

/-- One pair of graphs and one value correction for every datum in the prescribed
ball. The last two witnesses single out the initial wells in part (iii). -/
def Selection (P : Problem g) (q : Tuning g) (K₀ ε c C : ℝ) : Prop :=
  ∃ W lower upper : H g → ℝ, IsCorrection P W ∧ Graphs K₀ ε c C lower upper ∧
    (∀ x : H g, BoundedBy x K₀ → ∃ ξ ∈ centered g K₀,
      (∀ᵐ r ∂dx g, x r = ξ r + mean x) ∧ Regimes P W q x (lower ξ) (upper ξ)) ∧
    Attains P 0 ∧ Switches P q.a q 2

/-- Parameter range with the β threshold chosen after ε. -/
def InRange (ε₀ : ℝ) (β₀ : ℝ → ℝ) (ε β : ℝ) : Prop :=
  0 < ε ∧ ε < ε₀ ∧ 0 < β ∧ β < β₀ ε

/-- Joint limit within that range for the same tuning as in the construction. -/
def Third (ε₀ : ℝ) (β₀ : ℝ → ℝ) (choose : ℝ → ℝ → Tuning g) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ ε β : ℝ, InRange ε₀ β₀ ε β → ε < δ → β < δ →
      |share (choose ε β) 2 - (1 : ℝ) / 3| < η

/-- Theorem 1.3. Fix the geometry, radius of data and any admissible bump.
The choice of target and rates precedes all horizons, data and minimizers. -/
theorem theorem_1_3 (g : Geometry) (hg : Allowed g) (K₀ : ℝ) (hK : 0 < K₀)
    (N : Space g → ℝ) (hN : Test (annulus g) N) (hn : ∀ ξ, 0 ≤ N ξ) (hne : N ≠ 0) :
    ∃ (ε₀ : ℝ) (β₀ : ℝ → ℝ), 0 < ε₀ ∧ (∀ ε : ℝ, 0 < ε → ε < ε₀ → 0 < β₀ ε) ∧
    ∃ (choose : ℝ → ℝ → Tuning g) (c C : ℝ), 0 < c ∧ 0 < C ∧
      (∀ ε β : ℝ, InRange ε₀ β₀ ε β →
        let q := choose ε β
        let P := family g N ε β q.Λ
        TwoWells P K₀ q ∧ Selection P q K₀ ε c C) ∧
      Third ε₀ β₀ choose := by
  -- Candidate only. The family, spectral, selection and limit proofs are open.
  sorry

/-! ## The cubic example -/

/-- The exact cubic reaction for a distributed actuator on the interval. -/
def cubic (g : Geometry) (β : ℝ) (z : Space g → ℝ) : Problem g :=
  ⟨β, fun s => s ^ 3, z⟩

/-- Theorem 1.4. Every sufficiently small positive radius works after R and β
are fixed. The strictly cheaper competitor is an actual periodic response. -/
theorem theorem_1_4 (R β : ℝ) (hR : 0 < R) (hβ : 0 < β) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ R ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      let g : Geometry := ⟨1, r, R⟩
      ∃ z : Space g → ℝ, Test (annulus g) z ∧ (∀ ξ, z (-ξ) = z ξ) ∧
        let P := cubic g β z
        Model P ∧
        (∃ (a b : H g) (v w : U g), a ≠ b ∧ wells P = {a, b} ∧
          optima P = {(a, v), (b, w)} ∧ StrictFrequency P a ∧ StrictFrequency P b) ∧
        rho P < m P ∧ ∃ L u y, Loop P L u y ∧ cost P L u y / L < m P := by
  -- Candidate only. The smooth example and periodic comparison are open.
  sorry

end HeatSelection
