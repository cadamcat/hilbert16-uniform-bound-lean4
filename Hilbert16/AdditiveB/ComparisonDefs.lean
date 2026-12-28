import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Pi.Interval
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Comparison regions and linear difference majorants of the residual coefficients

Two families of residual coefficients that solve the same transport
equations, one exactly and one up to a small residual, are compared index
by index. Their difference at an imbalanced index solves the scalar transport
equation of that index, forced by the differences at strictly smaller
indices; at a balanced index it is the difference of two composition
coefficients. The forcing is bounded linearly in the lower differences by
the derivative of a field majorant in the state slot, composed with a common
majorant of both families. The recursive difference bound reads only strictly
smaller indices.

The power term `κ / w` of the transport operator is conjugated away near the
inner obstacle by the weight `max (1, W₀ / |w|) ^ κ`. The power of a fast index
is additive, so this weight is a product of scales of the single fast
variables and commutes with the composition and drift products; the scales
are bounded on the polygon. With it, every kernel step has a constant
independent of the index, so the recursive bounds grow at most geometrically.

Anchor comparisons run on the low part of the polygon, where every point is
reached from either vertex by a few segments of slope at most `1/2`; their
decay is measured by the real distance to the nearer vertex.
Source: `06-additive.tex:206–213,262–272,357–415,562–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The low part of the polygon: points whose height is less than half their real distance
to the vertices. It contains the radial working interval and every point of modulus at most
`R`. Source: `06-additive.tex:193–213,696–726`. -/
def residualLowRegion (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) : Set ℂ :=
  {w | w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
    2 * |w.im| < G.factor * R - |w.re|}

/-- The real distance from a point to the nearer vertex of the polygon of anchor `R`. -/
def residualVertexDepth (G : AdditiveLateralGeometry) (R : ℝ) (w : ℂ) : ℝ :=
  G.factor * R - |w.re|

/-- The linear majorant of a difference of two composition coefficients: the coefficient at
`μ` of `(∂_v F)(X, B(X)) · Δ(X)`, where `F` is a field majorant (the last slot is the state),
`B` a common majorant of both coefficient families and `Δ` a majorant of their difference,
all cut at the total degree of `μ`. Source: `06-additive.tex:255–264,357–415,594–604`. -/
def residualCompositionLinear (S : AdditiveBSpec)
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ) (β δ : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) : ℝ :=
  let N := additiveFastDegree μ
  ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (S.left.count + S.right.count + 1) =>
      if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
      else realFastPolynomial N β))
    (MvPolynomial.pderiv (Fin.last (S.left.count + S.right.count)) (realFastPolynomial N F)) *
    realFastPolynomial N δ).coeff (Finsupp.equivFunOnFinite.symm μ)

open Classical in
/-- The recursive bound of the differences of two coefficient families (first component:
transformation coefficients, second: balanced drift), for a field majorant `F`. An imbalanced
entry is the kernel constant `J μ` times the starting bound `B0 μ` plus the linear composition
majorant of the lower differences plus the drift differences: the state derivative of the
lower transformation differences, with loss `cauchy μ`, against the drift majorant `βc`, and
the state-derivative majorant `β'` of the second family against the lower drift differences.
A balanced entry of positive charge is the linear composition majorant; every other entry is
zero. Only strictly smaller indices are read. Source: `06-additive.tex:262–272,594–664,696–726`. -/
def residualDifferenceBound (S : AdditiveBSpec)
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (J cauchy B0 β βc β' : AdditiveFastIndex S → ℝ) : AdditiveFastIndex S → ℝ × ℝ :=
  (wellFounded_lt (α := AdditiveFastIndex S)).fix fun μ rec =>
    let δ : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).1 else 0
    let δc : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).2 else 0
    (if additiveImbalance S μ ≠ 0 then
        J μ * (B0 μ + residualCompositionLinear S F β δ μ +
          (cauchy μ * residualDriftMajorant S δ βc μ + residualDriftMajorant S β' δc μ))
      else 0,
     if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
        residualCompositionLinear S F β δ μ else 0)

/-- The total left degree of a fast index. -/
def residualLeftDegree {S : AdditiveBSpec} (μ : AdditiveFastIndex S) : ℕ :=
  ∑ i, residualLeftPart μ i

/-- The total degree of one side of a fast index (`true`: left, `false`: right). It indexes the
state reservoirs of the comparisons: a balanced drift factor of positive charge has both sides
nonzero, so every drift product lowers it, and it is bounded on the block of a request fixing
that side. -/
def residualSideDegree {S : AdditiveBSpec} (side : Bool) (μ : AdditiveFastIndex S) : ℕ :=
  if side then ∑ i, residualLeftPart μ i else ∑ j, residualRightPart μ j

/-- The state reservoirs `r_k = (r / 4) (1 + 2^{-k})`: from half the state radius down to a
quarter. Source: `06-additive.tex:416–455`. -/
def residualReservoir {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (k : ℕ) : ℝ :=
  T.stateRadius / 4 * (1 + (1 / 2 : ℝ) ^ k)

/-- The Cauchy loss of one state derivative from the reservoir `k - 1` to the reservoir `k`. -/
def residualReservoirCauchy {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (k : ℕ) : ℝ :=
  2 ^ (k + 2) / T.stateRadius

/-- The power of each fast variable; the power of a fast index is their weighted sum. -/
def residualPowerVector (S : AdditiveBSpec) : Fin (S.left.count + S.right.count) → ℝ :=
  Fin.append (fun i => (S.leftPower i : ℝ)) (fun j => (S.rightPower j : ℝ))

/-- The barrier scale of each fast variable at a point: `max (1, W₀ / |w|) ^ p_j`. Its monomial
at a fast index `μ` is the barrier weight `max (1, W₀ / |w|) ^ κ_μ`. -/
def residualBarrierScale (S : AdditiveBSpec) (W₀ : ℝ) (w : ℂ) :
    Fin (S.left.count + S.right.count) → ℝ :=
  fun j => Real.rpow (max 1 (W₀ / ‖w‖)) (residualPowerVector S j)

/-- The barrier weight of a power `κ` at a point. -/
def residualBarrierWeight (W₀ κ : ℝ) (w : ℂ) : ℝ :=
  Real.rpow (max 1 (W₀ / ‖w‖)) κ

/-- A bound for the inverse barrier scales on the polygon, where `|w| ≥ obstacle · q / 2` and
`q > 1`. -/
def residualBarrierLoss (G : AdditiveLateralGeometry) (S : AdditiveBSpec) (W₀ : ℝ) :
    Fin (S.left.count + S.right.count) → ℝ :=
  fun j => Real.rpow (2 * W₀ / G.obstacle) |residualPowerVector S j|

/-- The field majorant rescaled by the barrier losses of its fast monomials. -/
def residualBarrierFieldMajorant (G : AdditiveLateralGeometry) (S : AdditiveBSpec) (W₀ : ℝ)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) : ℝ :=
  residualFieldMajorant S α * ∏ j, residualBarrierLoss G S W₀ j ^ α (Fin.castSucc j)

open Classical in
/-- The common majorant of the coefficients of all anchors in barrier units: the majorant of the
transformation times the barrier losses of the index, and zero at the zero index (the
transformation has no constant term). -/
def residualAnchorMajorant {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (W₀ : ℝ)
    (ν : AdditiveFastIndex S) : ℝ :=
  if ν = 0 then 0 else
    T.majorant (residualLeftPart ν) (residualRightPart ν) *
      ∏ j, residualBarrierLoss T.geometry S W₀ j ^ ν j

/-- The recursive bound of the differences of the coefficients of two anchors, in barrier
units: kernel constant `J₀`, reservoirs indexed by one side's degree, starting bound the
majorant of the transformation in barrier units, both families bounded by
`residualAnchorMajorant`, and the state derivatives of the second anchor on half the state disk
bounded by `4 / r` times it. Source: `06-additive.tex:594–664,696–726`. -/
def residualAnchorDifferenceBound {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (W₀ J₀ : ℝ) (side : Bool) : AdditiveFastIndex S → ℝ × ℝ :=
  residualDifferenceBound S (residualBarrierFieldMajorant T.geometry S W₀) (fun _ => J₀)
    (fun μ => residualReservoirCauchy T (residualSideDegree side μ))
    (fun μ => T.majorant (residualLeftPart μ) (residualRightPart μ) *
      ∏ j, residualBarrierLoss T.geometry S W₀ j ^ μ j)
    (residualAnchorMajorant T W₀) (residualAnchorMajorant T W₀)
    (fun ν => 4 / T.stateRadius * residualAnchorMajorant T W₀ ν)

/-- The fast indices of a fixed-side request: the fixed side bounded by the request's index,
the free side arbitrary. The set is closed under smaller indices and contains every index of
the request's tail. -/
def residualRequestBlock {S : AdditiveBSpec} : AdditiveBTailRequest S → Set (AdditiveFastIndex S)
  | .left m => {μ | residualLeftPart μ ≤ m}
  | .right n => {μ | residualRightPart μ ≤ n}

/-- The coefficient of one kind: transformation (`true`) or balanced drift (`false`). -/
def residualCoefficientOf {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (kind : Bool) (upper : Bool) (q R : ℝ) (μ : AdditiveFastIndex S) (x : AdditiveBPoint S) : ℂ :=
  if kind then T.transformCoefficient upper q R μ x else T.driftCoefficient upper q R μ x

end Hilbert16.AdditiveB
