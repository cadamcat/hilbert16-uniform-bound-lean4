import Mathlib.Algebra.MvPolynomial.PDeriv
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Weighted monomials of the dummy-charge coefficients

The dummy-charge coefficients `v_1, …, v_n` of a dummy-charge flow solve a triangular polynomial system: the derivative of `v_k`
is a polynomial in the coefficients of lower order. Giving the variable of order `k` the weight `k`, the monomials of weight at most
`n` then solve a linear system whose matrix lowers the weight. Source: `06-additive.tex:1162–1176`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The weight of a multi-index: the variable `i` (the coefficient of order `i + 1`) has weight `i + 1`. -/
def indexWeight {n : ℕ} (α : Fin n →₀ ℕ) : ℕ := ∑ i : Fin n, ((i : ℕ) + 1) * α i

/-- The multi-indices of weight at most `n`. -/
def weightedIndices (n : ℕ) : Finset (Fin n →₀ ℕ) :=
  (((Finset.univ : Finset (Fin n → Fin (n + 1))).image (fun α i => (α i).val)).image
    Finsupp.equivFunOnFinite.symm).filter (fun α => indexWeight α ≤ n)

/-- The matrix of the derivation `X_k ↦ F_k` on monomials: the coefficient of `X^β` in the derivative of `X^α`. -/
def monomialFlowMatrix {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℂ) (α β : Fin n →₀ ℕ) : ℂ :=
  (∑ k, MvPolynomial.pderiv k (MvPolynomial.monomial α (1 : ℂ)) * F k).coeff β

/-- `∑_i X_i T^{i+1}`: the dummy-charge series of a state increment with indeterminate coefficients (`X_i` the coefficient of order
`i + 1`). -/
def flowSeries (n : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ i : Fin n, Polynomial.monomial ((i : ℕ) + 1) (MvPolynomial.X i)

/-- The right side of the recursion for the coefficient of order `k + 1`: `∑_{j ≥ 1} ∑_l c_{j,l} [T^{k+1-j}] (∑_i X_i T^{i+1})^l`. -/
def flowRecursion (n : ℕ) (c : ℕ → ℕ → ℂ) (k : Fin n) : MvPolynomial (Fin n) ℂ :=
  ∑ j ∈ Finset.Icc 1 ((k : ℕ) + 1), ∑ l ∈ Finset.range ((k : ℕ) + 2 - j),
    MvPolynomial.C (c j l) * ((flowSeries n) ^ l).coeff ((k : ℕ) + 1 - j)

/-- The dummy-charge coefficients `D_j (p, v)` of the retained drift at the endpoint `p` with the state `v`. -/
def driftChargeCoeff {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (R : ℝ)
    (q Q p : ℂ) (y : AdditiveBBoundedPoint S) (j : ℕ) (v : ℂ) : ℂ :=
  cauchyTaylorCoeff (dummyRadius T K Q) (fun P => driftB T K upper ‖q‖ (16 * R) q Q p y P v) j

/-- The coefficients `c_{j,l} = ∂_v^l D_j (p, H) / l!` of the drift recursion at the endpoint `p` and the state `H`. -/
def driftRecursionCoeff {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (R : ℝ)
    (q Q p : ℂ) (y : AdditiveBBoundedPoint S) (H : ℂ) (j l : ℕ) : ℂ :=
  iteratedDeriv l (fun v => driftChargeCoeff T K upper R q Q p y j v) H / (l.factorial : ℂ)

/-- The coefficient of `T^m` in `F (T, H + ∑_i X_i T^{i+1})` for `F (T, v) = ∑_j F_j (v) T^j`, given `c_{j,l} = ∂_v^l F_j (H) / l!`. -/
def compositionSum (n : ℕ) (c : ℕ → ℕ → ℂ) (m : ℕ) : MvPolynomial (Fin n) ℂ :=
  ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - j + 1),
    MvPolynomial.C (c j l) * ((flowSeries n) ^ l).coeff (m - j)

/-- The dummy-charge coefficients of the retained transformation at the inner endpoint with the state `v`. -/
def innerChargeCoeff {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (R : ℝ)
    (q Q : ℂ) (y : AdditiveBBoundedPoint S) (j : ℕ) (v : ℂ) : ℂ :=
  cauchyTaylorCoeff (dummyRadius T K Q) (fun P => innerTransformB T K upper ‖q‖ (16 * R) q Q y P v) j

/-- The dummy-charge coefficients of the final transformation at the outer endpoint with the state `v`. -/
def outerChargeCoeff {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (R : ℝ)
    (q Q : ℂ) (y : AdditiveBBoundedPoint S) (j : ℕ) (v : ℂ) : ℂ :=
  cauchyTaylorCoeff (dummyRadius T K Q)
    (fun P => outerTransformB T K upper ‖q‖ (16 * R) q Q (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y P v) j

/-- `c_{j,l} = ∂_v^l f_j (H) / l!`. -/
def stateTaylorCoeff (f : ℕ → ℂ → ℂ) (H : ℂ) (j l : ℕ) : ℂ :=
  iteratedDeriv l (f j) H / (l.factorial : ℂ)

/-- The weight-lowering matrix, at the passage point `p`, of the monomials of the dummy-charge coefficients of a budget-`n` flow with
pure-left state `H`. -/
def transferMatrix {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (n : ℕ) (upper : Bool) (R : ℝ)
    (q Q p : ℂ) (y : AdditiveBBoundedPoint S) (H : ℂ) : Matrix (weightedIndices n) (weightedIndices n) ℂ :=
  fun α β => monomialFlowMatrix (fun k => flowRecursion n (driftRecursionCoeff T n upper R q Q p y H) k) α.1 β.1

/-- The charge coefficient of order `n` as a polynomial in the endpoint dummy-charge coefficients of orders `1, …, n`. -/
def endpointPolynomial {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (n : ℕ) (upper : Bool) (R : ℝ)
    (q Q : ℂ) (y : AdditiveBBoundedPoint S) (H : ℂ) : MvPolynomial (Fin n) ℂ :=
  (if h : 0 < n then MvPolynomial.X ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ else MvPolynomial.C H) +
    compositionSum n (stateTaylorCoeff (outerChargeCoeff T n upper R q Q y) H) n

/-- The monomials of weight at most `n` of the dummy-charge coefficients `v_1, …, v_n`. -/
def coeffMonomials (n : ℕ) (v : Fin n → ℂ) : weightedIndices n → ℂ :=
  fun α => MvPolynomial.eval v (MvPolynomial.monomial α.1 (1 : ℂ))

end Hilbert16.AdditiveB
