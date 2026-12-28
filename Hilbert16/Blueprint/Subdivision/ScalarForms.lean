import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Challenge
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Prepared scalar fields and their physical coordinate charts

All identities are identities of fields on open pieces. Preparation data
declared as parameters are fixed before endpoint values are selected.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

def planeCoordinates (z : Plane) : Space 2 := ![z.1, z.2]

/-- Polynomial coefficient parameters together with fixed preparation data.
The evaluation identities ensure that the entire parameter family remains a
family of polynomial fields. Source: 09-subdivision.tex:3–16,746–795. -/
structure PolynomialFieldFamily (d a : ℕ) where
  field : Space a → PolynomialVectorField
  degree : ∀ p, (field p).DegreeLE d
  parameter : PolynomialVectorField → Space a
  recovery : ∀ V, V.DegreeLE d → field (parameter V) = V
  first : MvPolynomial (Fin (a + 2)) ℝ
  second : MvPolynomial (Fin (a + 2)) ℝ
  evaluation : ∀ p z, (field p).toFun z =
    (MvPolynomial.eval (Fin.append p (planeCoordinates z)) first,
      MvPolynomial.eval (Fin.append p (planeCoordinates z)) second)

/-- A scalar chart with nonzero physical clock velocity. Its current state
field includes the derivative of every moving center used by the chart.
Source: 09-subdivision.tex:78–105,148–158,407–419. -/
structure ScalarIdentityPiece {d a : ℕ} (A : PolynomialFieldFamily d a) where
  region : Set (Space (a + 2))
  region_fiber_open : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ region}
  region_definable : Preparation.GloballySubanalytic region
  coordinate : Space (a + 2) → Plane
  coordinate_analytic : ∀ p, AnalyticOnNhd ℝ
    (fun z : Plane => coordinate (Fin.append p (planeCoordinates z)))
    {z | Fin.append p (planeCoordinates z) ∈ region}
  coordinate_definable : ∀ j : Fin 2, Preparation.GloballySubanalyticOn region
    (fun x => if j = 0 then (coordinate x).1 else (coordinate x).2)
  chart_regular : ∀ p z, Fin.append p (planeCoordinates z) ∈ region →
    Function.Bijective (fderiv ℝ (fun w : Plane => coordinate (Fin.append p (planeCoordinates w))) z)
  chart_injective : ∀ p, Set.InjOn
    (fun z : Plane => coordinate (Fin.append p (planeCoordinates z)))
    {z | Fin.append p (planeCoordinates z) ∈ region}
  positive_clock : ∀ x ∈ region, 0 < (coordinate x).1
  scalar : Space a → Plane → ℝ
  clockVelocity : Space (a + 2) → ℝ
  clock_velocity : ∀ p z, Fin.append p (planeCoordinates z) ∈ region →
    clockVelocity (Fin.append p (planeCoordinates z)) =
      fderiv ℝ (fun w : Plane => (coordinate (Fin.append p (planeCoordinates w))).1) z
        ((A.field p).toFun z)
  clock_nonzero : ∀ x ∈ region, clockVelocity x ≠ 0
  field_identity : ∀ p z, Fin.append p (planeCoordinates z) ∈ region →
    let x := Fin.append p (planeCoordinates z)
    (coordinate x).1 *
      fderiv ℝ (fun w : Plane => (coordinate (Fin.append p (planeCoordinates w))).2) z
        ((A.field p).toFun z) = clockVelocity x * scalar p (coordinate x)

/-- Rational profile monomials use actual current clock and state values.
Zero exponents in both variables are retained as ordinary arguments instead.
Source: 09-subdivision.tex:233–254,384–401. -/
structure ScalarProfiles (a : ℕ) where
  count : ℕ
  coefficient : Fin count → Space a → ℝ
  clockPower : Fin count → ℚ
  statePower : Fin count → ℚ
  nonconstant : ∀ j, clockPower j ≠ 0 ∨ statePower j ≠ 0

def ScalarProfiles.value {a : ℕ} (X : ScalarProfiles a) (p : Space a) (τ z : ℝ) :
    Space X.count :=
  fun j => X.coefficient j p * Real.rpow τ (X.clockPower j : ℝ) *
    Real.rpow z (X.statePower j : ℝ)

/-- A bounded analytic factor on larger complex argument boxes. The admitted
ordinary arguments and state have fixed spare room.
Source: 09-subdivision.tex:69–76,233–254,384–401. -/
structure ScalarFactor (a r : ℕ) where
  ordinaryCount : ℕ
  ordinary : Space a → Space ordinaryCount
  center : ComplexSpace (ordinaryCount + r + 1)
  radius : ℝ
  radius_positive : 0 < radius
  field : BoundedAnalyticField (ordinaryCount + r + 1)
  larger_room : Metric.ball center (2 * radius) ⊆ field.domain

def ScalarFactor.arguments {a r : ℕ} (f : ScalarFactor a r)
    (p : Space a) (X : Space r) (z : ℝ) : Space (f.ordinaryCount + r + 1) :=
  Fin.append (Fin.append (f.ordinary p) X) (fun _ : Fin 1 => z)

def ScalarFactor.value {a r : ℕ} (f : ScalarFactor a r)
    (p : Space a) (X : Space r) (z : ℝ) : ℝ :=
  f.field.realValue (f.arguments p X z)

/-- Exact normalized monomial annulus, with uniform smallness of both the
factor correction and its logarithmic state derivative.
Source: 09-subdivision.tex:233–254. -/
structure AnnulusForm {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (ε : ℝ) where
  profiles : ScalarProfiles a
  factor : ScalarFactor a profiles.count
  amplitude : Space a → ℝ
  clockPower : ℚ
  statePower : ℤ
  amplitude_nonzero : ∀ x ∈ P.region, amplitude (fun j => x (Fin.castAdd 2 j)) ≠ 0
  positive_state : ∀ x ∈ P.region, 0 < (P.coordinate x).2
  normalized : ∀ p, factor.value p 0 0 = 1
  profile_only : ∀ p X z, factor.value p X z = factor.value p X 0
  bounds : ∀ x ∈ P.region,
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2
    let X := profiles.value p τ z
    (∀ j, |X j| < ε) ∧
    complexify (factor.arguments p X 0) ∈ Metric.ball factor.center factor.radius ∧
    |factor.value p X 0 - 1| +
      |∑ j, (profiles.statePower j : ℝ) * X j *
        fderiv ℝ (fun Y => factor.value p Y 0) X (Pi.single j 1)| < ε
  identity : ∀ x ∈ P.region,
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2
    P.scalar p (τ, z) = amplitude p * Real.rpow τ (clockPower : ℝ) *
      z ^ statePower * factor.value p (profiles.value p τ z) 0

/-- A simple-root chart retains one fixed profile neighborhood before
later contact refinements. Every nearby profile keeps the root equation
and the same derivative margin.
Source: 09-subdivision.tex:370–399. -/
def ScalarRootProfileRoom {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (profiles : ScalarProfiles a)
    (factor : ScalarFactor a profiles.count)
    (root : Space a → Space profiles.count → ℝ) (margin : ℝ) : Prop :=
  ∃ radius : ℝ, 0 < radius ∧ ∀ x ∈ P.region,
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let X := profiles.value p (P.coordinate x).1 1
    ∀ Y : Space profiles.count, ‖Y - X‖ < radius →
      factor.value p Y (root p Y) = 0 ∧
        margin ≤ |deriv (factor.value p Y) (root p Y)|

/-- Terminal boxes have pure-time profiles. A nozero box retains a lower
bound; a simple-root box retains a regular root on a larger argument domain.
Source: 09-subdivision.tex:365–401. -/
structure TerminalBoxForm {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (ε : ℝ) where
  profiles : ScalarProfiles a
  pure_time : ∀ j, profiles.statePower j = 0
  factor : ScalarFactor a profiles.count
  amplitude : Space a → ℝ
  amplitude_positive : ∀ x ∈ P.region, 0 < amplitude (fun j => x (Fin.castAdd 2 j))
  clockPower : ℚ
  profile_small : ∀ x ∈ P.region, ∀ j,
    |profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| < ε
  room : ∀ x ∈ P.region,
    complexify (factor.arguments (fun j => x (Fin.castAdd 2 j))
      (profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
      (P.coordinate x).2) ∈ Metric.ball factor.center factor.radius
  identity : ∀ x ∈ P.region,
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2
    P.scalar p (τ, z) = amplitude p * Real.rpow τ (clockPower : ℝ) *
      factor.value p (profiles.value p τ 1) z
  alternative :
    (∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ |factor.value (fun j => x (Fin.castAdd 2 j))
        (profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) ∨
    (∃ (root : Space a → Space profiles.count → ℝ) (c : ℝ), 0 < c ∧
      (∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := profiles.value p (P.coordinate x).1 1
        factor.value p X (root p X) = 0 ∧
        c ≤ |deriv (factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        factor.value p 0 (root p 0) = 0 ∧ c ≤ |deriv (factor.value p 0) (root p 0)|) ∧
      ScalarRootProfileRoom P profiles factor root c)

/-- The nonterminal pole-free boxes retain a complex state disk and the
finite jet lower bound used by the box induction.
Source: 09-subdivision.tex:311–340. -/
structure UniformBoxForm {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) where
  order : ℕ
  radius : ℝ
  constant : ℝ
  radius_positive : 0 < radius
  constant_positive : 0 < constant
  scale : Space a → ℝ → ℝ
  scale_positive : ∀ x ∈ P.region, 0 < scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
  extension : Space a → ℝ → ℂ → ℂ
  analytic : ∀ p τ, AnalyticOnNhd ℂ (extension p τ) (Metric.ball 0 (2 * radius))
  actual : ∀ x ∈ P.region,
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    extension p (P.coordinate x).1 (P.coordinate x).2 = (P.scalar p (P.coordinate x) : ℂ)
  estimates : ∀ x ∈ P.region,
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    |(P.coordinate x).2| < radius ∧
    (∀ z ∈ Metric.ball (0 : ℂ) (2 * radius), ‖extension p τ z‖ ≤ constant * scale p τ) ∧
    scale p τ ≤ ∑ j ∈ Finset.range (order + 1),
      ‖iteratedDeriv j (extension p τ) ((P.coordinate x).2 : ℂ)‖

end Hilbert16.Blueprint
