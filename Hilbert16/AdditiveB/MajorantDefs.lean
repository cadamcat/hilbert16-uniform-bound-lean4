import Mathlib.Data.DFinsupp.WellFounded
import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Vertex weights and recursive majorants of the residual coefficients

The zero-data inverse of the lateral transport operator loses an exponential
factor at points of the vertex balls that lie outside the polygon. These
points carry the weight `exp (2 b(n) e_L(w) + 2 a(m) e_R(w))`, where `e_L`,
`e_R` are the distances to the left and right vertices there and `a(m)`,
`b(n)` are the left and right charges of the fast index; the weights are
multiplicative in the fast index, so they commute with the composition and
drift products. The real majorants of the field's Taylor coefficients, of
the composition coefficients and of the drift products use the same finite
cutoffs as the actual coefficients. The recursive majorant reads only
strictly smaller indices.
Source: `06-additive.tex:206–213,333–347,357–430`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The left vertex `-factor R` of the lateral polygons. -/
def residualLeftVertex (G : AdditiveLateralGeometry) (R : ℝ) : ℂ :=
  ((-(G.factor * R) : ℝ) : ℂ)

/-- The right vertex `factor R` of the lateral polygons. -/
def residualRightVertex (G : AdditiveLateralGeometry) (R : ℝ) : ℂ :=
  ((G.factor * R : ℝ) : ℂ)

open Classical in
/-- The distance to the left vertex at points of its ball outside the polygon; zero elsewhere. -/
def residualLeftExcess (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (w : ℂ) : ℝ :=
  if w ∈ Metric.ball (residualLeftVertex G R) G.vertexRadius ∧
      w ∉ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper then
    ‖w - residualLeftVertex G R‖ else 0

open Classical in
/-- The distance to the right vertex at points of its ball outside the polygon; zero elsewhere. -/
def residualRightExcess (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (w : ℂ) : ℝ :=
  if w ∈ Metric.ball (residualRightVertex G R) G.vertexRadius ∧
      w ∉ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper then
    ‖w - residualRightVertex G R‖ else 0

/-- The vertex weight with rates `lamL` at the left and `lamR` at the right vertex. -/
def residualWeight (G : AdditiveLateralGeometry) (upper : Bool) (q R lamL lamR : ℝ) (w : ℂ) : ℝ :=
  Real.exp (lamL * residualLeftExcess G upper q R w + lamR * residualRightExcess G upper q R w)

/-- The vertex weight of one fast index: twice its right charge at the left vertex and twice
its left charge at the right vertex. -/
def residualIndexWeight (G : AdditiveLateralGeometry) (S : AdditiveBSpec) (upper : Bool) (q R : ℝ)
    (μ : AdditiveFastIndex S) (w : ℂ) : ℝ :=
  residualWeight G upper q R (2 * (additiveRightCharge S μ : ℝ)) (2 * (additiveLeftCharge S μ : ℝ)) w

/-- The scale of each fast variable whose monomials give the index weights. -/
def residualFastScale (G : AdditiveLateralGeometry) (S : AdditiveBSpec) (upper : Bool) (q R : ℝ)
    (w : ℂ) : Fin (S.left.count + S.right.count) → ℝ :=
  Fin.append (fun i => Real.exp (2 * (S.left.weight i : ℝ) * residualRightExcess G upper q R w))
    (fun j => Real.exp (2 * (S.right.weight j : ℝ) * residualLeftExcess G upper q R w))

/-- The left part of a fast index. -/
def residualLeftPart {S : AdditiveBSpec} (μ : AdditiveFastIndex S) : Fin S.left.count → ℕ :=
  fun i => μ (Fin.castAdd S.right.count i)

/-- The right part of a fast index. -/
def residualRightPart {S : AdditiveBSpec} (μ : AdditiveFastIndex S) : Fin S.right.count → ℕ :=
  fun j => μ (Fin.natAdd S.left.count j)

/-- The Cauchy constant of the field's Taylor coefficients on half its fast and state boxes. -/
def residualCauchyConstant (S : AdditiveBSpec) : ℝ :=
  2 * Real.exp 1 * ((S.left.count + S.right.count + 1 : ℕ) : ℝ)

open Classical in
/-- The Taylor majorant of the field at zero fast variables: zero on the pure state
increments, and the Cauchy bound on half the fast and state boxes otherwise. -/
def residualFieldMajorant (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) : ℝ :=
  if ∀ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i) = 0 then 0 else
    S.field.bound * (residualCauchyConstant S / S.profileRadius) ^ (∑ i, α (Fin.castAdd 1 i)) *
      (residualCauchyConstant S / S.stateRadius) ^ α (Fin.last (S.left.count + S.right.count))

/-- A real finite total-degree polynomial with the given coefficients. -/
def realFastPolynomial {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
      (c (fun i => (μ i).val))

/-- The majorant of one composition coefficient: the same finite composition with the field
majorant and the coefficient majorants `β`. -/
def residualCompositionMajorant (S : AdditiveBSpec) (β : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) : ℝ :=
  let N := additiveFastDegree μ
  ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (S.left.count + S.right.count + 1) =>
      if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
      else realFastPolynomial N β)) (realFastPolynomial N (residualFieldMajorant S))).coeff
    (Finsupp.equivFunOnFinite.symm μ)

/-- The majorant of one drift product from majorants of the state derivatives and of the
balanced drift. -/
def residualDriftMajorant (S : AdditiveBSpec) (β βc : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) : ℝ :=
  (realFastPolynomial (additiveFastDegree μ) β *
      realFastPolynomial (additiveFastDegree μ) βc).coeff (Finsupp.equivFunOnFinite.symm μ)

open Classical in
/-- The recursive majorant (first component: transformation coefficients, second: balanced
drift). An imbalanced entry is the kernel constant `J μ` times the composition majorant plus
the state-derivative loss `cauchy μ` times the drift majorant; a balanced entry of positive
charge is the composition majorant; every other entry is zero. Only strictly smaller indices
are read. Source: `06-additive.tex:262–272,333–347,357–430`. -/
def residualRecursiveBound (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ) :
    AdditiveFastIndex S → ℝ × ℝ :=
  (wellFounded_lt (α := AdditiveFastIndex S)).fix fun μ rec =>
    let β : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).1 else 0
    let βc : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).2 else 0
    (if additiveImbalance S μ ≠ 0 then
        J μ * (residualCompositionMajorant S β μ + cauchy μ * residualDriftMajorant S β βc μ)
      else 0,
     if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
        residualCompositionMajorant S β μ else 0)

/-- The decaying vertex of an imbalance: the left vertex when `Δ > 0`, the right one otherwise. -/
def residualStartVertex (G : AdditiveLateralGeometry) (R : ℝ) (Δ : ℤ) : ℂ :=
  if 0 < Δ then residualLeftVertex G R else residualRightVertex G R

/-- The opposite vertex of an imbalance. -/
def residualFarVertex (G : AdditiveLateralGeometry) (R : ℝ) (Δ : ℤ) : ℂ :=
  if 0 < Δ then residualRightVertex G R else residualLeftVertex G R

/-- The weighted zero-data inverse bound for the lateral transport operator
`t' + (Δ (1 + γ/w) + κ/w) t` with zero data at the decaying vertex, with constant `J`, at the
targets in `region upper q R`, for a geometry `G` and Möbius coefficients `γ` with
`θ₀ ‖γ‖ ≤ q`. Source: `06-additive.tex:333–347`. -/
def ResidualKernelBoundOn (G : AdditiveLateralGeometry) (θ₀ : ℝ) (Δ : ℤ) (κ lamL lamR J : ℝ)
    (region : Bool → ℝ → ℝ → Set ℂ) : Prop :=
  ∀ (upper : Bool) (q R : ℝ), G.threshold < q → 4 * q < R → ∀ γ : ℂ, θ₀ * ‖γ‖ ≤ q →
    ∀ (t f : ℂ → ℂ) (M : ℝ), ContinuousOn f (G.domain upper q R) →
      (∀ w ∈ G.domain upper q R, ‖f w‖ ≤ M * residualWeight G upper q R lamL lamR w) →
      (∀ w ∈ G.domain upper q R,
        HasDerivAt t (f w - ((Δ : ℂ) * (1 + γ / w) + (κ : ℂ) / w) * t w) w) →
      t (residualStartVertex G R Δ) = 0 →
      ∀ w ∈ G.domain upper q R, w ∈ region upper q R →
        ‖t w‖ ≤ J * M * residualWeight G upper q R lamL lamR w

/-- The weighted zero-data inverse bound on the whole extended polygon. -/
def ResidualKernelBound (G : AdditiveLateralGeometry) (θ₀ : ℝ) (Δ : ℤ) (κ lamL lamR J : ℝ) :
    Prop :=
  ResidualKernelBoundOn G θ₀ Δ κ lamL lamR J (fun upper q R => G.domain upper q R)

/-- The ratio bound of fast powers to charges used by the uniform kernel constants. -/
def residualPowerRatio (D : AdditiveBRoomData) : ℝ :=
  2 * ((∑ i, |(D.leftPower i : ℝ)|) + ∑ j, |(D.rightPower j : ℝ)|)

end Hilbert16.AdditiveB
