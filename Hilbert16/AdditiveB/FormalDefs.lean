import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The formal slow recursion of the residual coefficients

In `h = 1 / w` the slow derivative is `∂_w = h (D_X - h ∂_h)`, where
`D_X = Σ r_j X_j ∂_{X_j}` is the weighted Euler operator of the profiles
(the clock correction included). Writing a coefficient as `Σ_j c_j(X, u, η) h^j`,
the imbalanced equation `t' + (Δ(1+Z) + κ/w) t = [G(X,E,H,u+t) - ∂_u t 𝒞]_μ`
becomes the recursion
`Δ (1 + Z) c_j = F_j - (D_X c_{j-1} - (j - 1 - κ) c_{j-1})`,
with `F_j` the `h^j` coefficient of the composed field minus the drift
product, and the balanced drift is the `h^j` coefficient of the composed
field. The field's Taylor coefficients at zero fast variables do not depend
on `h`. The recursion is triangular: a coefficient reads only smaller slow
orders, or the same slow order at smaller total fast degree, because
`G(X,0,0,·) = 0` and neither the transformation nor the drift has a constant
term. It is defined order by order in `h`, and inside one order degree by
degree. Source: `06-additive.tex:247–281,475–493`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The profile slots of the slow arguments, the clock correction last. -/
def formalProfiles (S : AdditiveBSpec) (x : AdditiveBSlowArguments S) :
    ComplexSpace (S.slow.count + 1) :=
  fun i => x (Fin.castAdd (1 + S.ordinaryDimension) i)

/-- The state slot of the slow arguments. -/
def formalState (S : AdditiveBSpec) (x : AdditiveBSlowArguments S) : ℂ :=
  x (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1)))

/-- The field at independent slow arguments (profiles without the clock
correction, ordinary parameters), fast variables and state. -/
def residualFormalFieldValue (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (fast : ComplexSpace (S.left.count + S.right.count)) (v : ℂ) : ℂ :=
  S.field.value (Fin.append (Fin.append (Fin.append (Fin.append
    (fun i => formalProfiles S x (Fin.castAdd 1 i))
    (fun i => fast (Fin.castAdd S.right.count i)))
    (fun i => fast (Fin.natAdd S.left.count i))) (fun _ : Fin 1 => v))
    (fun i => x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))))

/-- Independent derivatives of the field at zero fast variables and state
increment zero, at independent slow arguments. At the lateral arguments of a
point they are `additiveBFieldTaylor`. Source: `06-additive.tex:255–264,475–493`. -/
def residualFormalTaylor (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) : ℂ :=
  profileTaylorCoefficient (p := 0) α (fun y => residualFormalFieldValue S x
    (fun i => y (Fin.castAdd 1 i)) (formalState S x + y (Fin.last (S.left.count + S.right.count)))) 0

/-- A finite total-degree polynomial with coefficients in a commutative semiring. -/
def ringFastPolynomial {R : Type*} [CommSemiring R] {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → R) :
    MvPolynomial (Fin n) R :=
  ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
      (c (fun i => (μ i).val))

/-- The coefficient at `μ` of `F(X, T)` with `T = Σ_ν t_ν X^ν`, both cut at the
total degree of `μ`, over a commutative ring. With complex coefficients this is the
formula of `additiveBCompositionCoefficient`. -/
def ringCompositionCoefficient {R : Type*} [CommRing R] {n : ℕ} (F : (Fin (n + 1) → ℕ) → R)
    (t : (Fin n → ℕ) → R) (μ : Fin n → ℕ) : R :=
  let N := additiveFastDegree μ
  ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) =>
      if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else ringFastPolynomial N t))
    (ringFastPolynomial N F)).coeff (Finsupp.equivFunOnFinite.symm μ)

/-- The coefficient at `μ` of the product of two fast series, both cut at the total
degree of `μ`. -/
def ringConvolutionCoefficient {R : Type*} [CommRing R] {n : ℕ} (a b : (Fin n → ℕ) → R)
    (μ : Fin n → ℕ) : R :=
  (ringFastPolynomial (additiveFastDegree μ) a * ringFastPolynomial (additiveFastDegree μ) b).coeff
    (Finsupp.equivFunOnFinite.symm μ)

/-- The polynomial in `h` of the slow orders `0, …, j` of one coefficient. -/
def formalSlowPolynomial (c : ℕ → ℂ) (j : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (j + 1), Polynomial.C (c i) * Polynomial.X ^ i

/-- The state derivative of a function of the slow arguments, the other slots frozen. -/
def formalStateDeriv (S : AdditiveBSpec) (f : AdditiveBSlowArguments S → ℂ)
    (x : AdditiveBSlowArguments S) : ℂ :=
  deriv (fun u => f (additiveBSlowState S x u)) (formalState S x)

/-- Multiply the profile slot `i` by `exp (r_i s)`, with `r_i` the weight of the profile. -/
def formalProfileScale (S : AdditiveBSpec) (s : ℂ) (x : AdditiveBSlowArguments S) :
    AdditiveBSlowArguments S :=
  Fin.append
    (fun i => Complex.exp ((additiveSlowWeight S.slow i : ℂ) * s) * formalProfiles S x i)
    (fun k => x (Fin.natAdd (S.slow.count + 1) k))

/-- The weighted Euler operator `D_X = Σ r_i X_i ∂_{X_i}` of the profiles: the derivative
of `w ↦ f(X(w))` is `D_X f / w`. Source: `06-additive.tex:475–480`. -/
def formalEuler (S : AdditiveBSpec) (f : AdditiveBSlowArguments S → ℂ)
    (x : AdditiveBSlowArguments S) : ℂ :=
  deriv (fun s : ℂ => f (formalProfileScale S s x)) 0

/-- The `h^j` coefficient of the composed field `[G(X,E,H,u+t)]_μ`, where each
transformation coefficient is the formal series of the array.
Source: `06-additive.tex:255–264,475–493`. -/
def residualFormalComposition (S : AdditiveBSpec) (c : AdditiveBFormalArray S)
    (μ : AdditiveFastIndex S) (j : ℕ) (x : AdditiveBSlowArguments S) : ℂ :=
  (ringCompositionCoefficient (fun α => Polynomial.C (residualFormalTaylor S x α))
    (fun ν => formalSlowPolynomial (fun i => c true ν i x) j) μ).coeff j

/-- The `h^j` coefficient of the drift product `[∂_u t · 𝒞]_μ` of the formal series.
Source: `06-additive.tex:262–265`. -/
def residualFormalDrift (S : AdditiveBSpec) (c : AdditiveBFormalArray S)
    (μ : AdditiveFastIndex S) (j : ℕ) (x : AdditiveBSlowArguments S) : ℂ :=
  (ringConvolutionCoefficient
    (fun ν => formalSlowPolynomial (fun i => formalStateDeriv S (c true ν i) x) j)
    (fun ν => formalSlowPolynomial (fun i => c false ν i x) j) μ).coeff j

/-- The value of the coefficient `(kind, μ, j)` from the array of the coefficients
already defined: the imbalanced recursion divided by its diagonal `Δ (1 + Z)`, the
balanced composition for the drift of positive charge, and `0` otherwise.
Source: `06-additive.tex:262–272,475–493`. -/
def residualFormalNext (S : AdditiveBSpec) (c : AdditiveBFormalArray S) (kind : Bool)
    (μ : AdditiveFastIndex S) (j : ℕ) (x : AdditiveBSlowArguments S) : ℂ :=
  if kind then
    (if additiveImbalance S μ = 0 then 0 else
      (residualFormalComposition S c μ j x - residualFormalDrift S c μ j x -
        (if j = 0 then 0 else formalEuler S (c true μ (j - 1)) x -
          (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) * c true μ (j - 1) x)) /
      ((additiveImbalance S μ : ℂ) * (1 + formalProfiles S x (Fin.last S.slow.count))))
  else
    (if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
      residualFormalComposition S c μ j x else 0)

/-- Define the coefficients of slow order `j` and total fast degree `N`; keep the others. -/
def residualFormalStep (S : AdditiveBSpec) (j N : ℕ) (c : AdditiveBFormalArray S) :
    AdditiveBFormalArray S :=
  fun kind μ i x => if i = j ∧ additiveFastDegree μ = N then residualFormalNext S c kind μ j x
    else c kind μ i x

/-- Inside the slow order `j`: after `N` steps the coefficients of order `j` and total
degree below `N` are defined. -/
def residualFormalInner (S : AdditiveBSpec) (j : ℕ) (c : AdditiveBFormalArray S) :
    ℕ → AdditiveBFormalArray S
  | 0 => c
  | N + 1 => residualFormalStep S j N (residualFormalInner S j c N)

/-- After `j` slow orders all coefficients of order below `j` are defined; the others
are still zero. -/
def residualFormalOuter (S : AdditiveBSpec) : ℕ → AdditiveBFormalArray S
  | 0 => 0
  | j + 1 => fun kind μ i x =>
      residualFormalInner S j (residualFormalOuter S j) (additiveFastDegree μ + 1) kind μ i x

/-- The formal slow coefficients of the residual transformation and drift, determined
by the field alone. Source: `06-additive.tex:262–272,475–493`. -/
def residualFormalCoeffs (S : AdditiveBSpec) : AdditiveBFormalArray S :=
  fun kind μ j x => residualFormalOuter S (j + 1) kind μ j x

/-- The fixed slow box of the field on which the recursion holds: profiles in the
field's profile box with clock correction below `1/2`, state and ordinary parameters
in the field's boxes. -/
def residualFormalFieldBox (S : AdditiveBSpec) : Set (AdditiveBSlowArguments S) :=
  additiveBFormalBox S (min S.profileRadius (1 / 2)) (min S.parameterRadius S.stateRadius)

end Hilbert16.AdditiveB
