import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ExtractedDescent
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Canonical terminal arrays of the damped additive passage

After every numerical anchor and cutoff has retired, a terminal coefficient of
the damped additive passage is a locally finite sum of analytic ordinary germs
times formal monomials in the two clocks: the exact charge shift
`P = exp (-(Q - q))`, fixed rational powers of the clocks, their logarithms,
and finitely many small arguments (rational powers of `q / Q`, of `Q⁻¹`, of
`q⁻¹` for a large inner clock, and these powers times the logarithms that the
expansion keeps). Each formal clock function is read on a flag chart through
the exact affine formula of its clock: a primary clock `c Z_{i₀} (1 + Θ)` gives
the shift monomial of `Z_{i₀}`, its background factor and the binomial or
logarithmic series of the strictly smaller unit part `Θ`; a bounded inner clock
is an ordinary argument. The coefficients are fixed independently of the
chart, so the same data define the terminal array of every flag substitution.

Source: `06-additive.tex:1065–1089,1173–1434,1713–1748`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The coefficientwise sum `∑ cᵢ Mᵢ` of germ multiples of formal arrays (the
zero array when the coefficientwise sums do not form an array). -/
def germSum {ι : Type*} (c : ι → ComplexOrdinaryGerm b) (M : ι → FlagArray m n b) :
    FlagArray m n b :=
  arrayOfCoeff fun ν => ∑ᶠ i, c i * (M i).coeff ν

/-- A family of formal arrays is summable when every exponent occurs in
finitely many members and the union of their supports is successive-prefix
left finite. -/
def ArraySummable {ι : Type*} (M : ι → FlagArray m n b) : Prop :=
  (∀ ν, {i | (M i).coeff ν ≠ 0}.Finite) ∧ PrefixLeftFinite (⋃ i, Function.support (M i).coeff)

/-- A formal array is late after the node `i` when every exponent of its support
vanishes at the nodes up to `i`. -/
def ArrayLate (i : Fin m) (x : FlagArray m n b) : Prop :=
  ∀ ν ∈ Function.support x.coeff, ∀ j, j ≤ i → exponentCoordinates m ν j = 0

/-- The formal power series `∑ cⱼ xʲ` with constant coefficients. -/
def constantSeries (c : ℕ → ℂ) (x : FlagArray m n b) : FlagArray m n b :=
  germSum (fun j => ordinaryGermAt b fun _ => c j) fun j => x ^ j

/-- The real binomial coefficients `α (α - 1) ⋯ (α - j + 1) / j!`. -/
def binomialCoefficient (α : ℝ) (j : ℕ) : ℂ :=
  (((descPochhammer ℝ j).eval α / (j.factorial : ℝ) : ℝ) : ℂ)

/-- The coefficients of `log (1 + x) = ∑_{j ≥ 1} (-1)^(j+1) xʲ / j`. -/
def logCoefficient (j : ℕ) : ℂ :=
  if j = 0 then 0 else (-1 : ℂ) ^ (j + 1) / (j : ℂ)

/-- The leading node of a primary combination: its first nonzero coefficient. -/
def primaryLead {D : RealFlagCoordinates F n b} (P : PrimaryCombination D) : Fin m :=
  Classical.choose P.positive_leading

/-- The formal value `∑ cᵢ Zᵢ + o` of a primary combination. -/
def primaryFormal (D : RealFlagCoordinates F n b) (P : PrimaryCombination D) : FlagArray m n b :=
  (∑ j, flagConstant m (fun _ => (P.coefficient j : ℂ)) * formalScale D j) +
    flagConstant m (fun t => (P.ordinary.value t : ℂ))

/-- The formal reciprocal of the leading term `c Z_{i₀}`:
`c⁻¹ exp (F_{i₀} · Z) exp (-β_{i₀})`. -/
def primaryLeadInverse (D : RealFlagCoordinates F n b) (P : PrimaryCombination D) :
    FlagArray m n b :=
  flagConstant m (fun _ => ((P.coefficient (primaryLead P))⁻¹ : ℂ)) *
    flagMonomial m (F.coefficient (primaryLead P)) *
    flagConstant m (fun t => (Real.exp (-D.background t (primaryLead P)) : ℂ))

/-- The unit part `Θ` of a primary combination: `∑ cᵢ Zᵢ + o = c Z_{i₀} (1 + Θ)`. -/
def primaryUnitPart (D : RealFlagCoordinates F n b) (P : PrimaryCombination D) :
    FlagArray m n b :=
  primaryFormal D P * primaryLeadInverse D P - 1

/-- The formal real power of a clock: for a primary clock
`(c Z_{i₀})^α (1 + Θ)^α`, with `Z_{i₀}^α = exp (α F_{i₀} · Z + α β_{i₀})` and
`c^α = exp (α log c)`; for a bounded clock the ordinary power `exp (α log q)`. Source: `06-additive.tex:1185–1196`. -/
def formalClockPower (D : RealFlagCoordinates F n b) {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (α : ℝ) : ClockExpression D r primary → FlagArray m n b
  | .primary i =>
      flagMonomial m (-(α • F.coefficient (primaryLead (primary i)))) *
        flagConstant m (fun t => ((Real.exp (α * (Real.log ((primary i).coefficient
          (primaryLead (primary i))) + D.background t (primaryLead (primary i)))) : ℝ) : ℂ)) *
        constantSeries (binomialCoefficient α) (primaryUnitPart D (primary i))
  | .ordinary v => flagConstant m (fun t => ((Real.exp (α * Real.log (v.value t)) : ℝ) : ℂ))

/-- The formal logarithm of a clock: for a primary clock
`log c + β_{i₀} + F_{i₀} · Z + log (1 + Θ)`; for a bounded clock the ordinary
logarithm. Source: `06-additive.tex:1185–1196,1211–1218`. -/
def formalClockLog (D : RealFlagCoordinates F n b) {r : ℕ} {primary : Fin r → PrimaryCombination D} :
    ClockExpression D r primary → FlagArray m n b
  | .primary i =>
      flagConstant m (fun t => ((Real.log ((primary i).coefficient (primaryLead (primary i))) +
          D.background t (primaryLead (primary i)) : ℝ) : ℂ)) +
        (∑ j, flagConstant m (fun _ => (F.coefficient (primaryLead (primary i)) j : ℂ)) *
          formalScale D j) +
        constantSeries logCoefficient (primaryUnitPart D (primary i))
  | .ordinary v => flagConstant m (fun t => ((Real.log (v.value t) : ℝ) : ℂ))

/-- The formal exponential `exp q` of a clock (the inverse of `formalDecay`). -/
def formalGrowth (D : RealFlagCoordinates F n b) {r : ℕ} {primary : Fin r → PrimaryCombination D} :
    ClockExpression D r primary → FlagArray m n b
  | .primary i => flagMonomial m (-(primary i).coefficient) *
      flagConstant m (fun t => (Real.exp ((primary i).ordinary.value t) : ℂ))
  | .ordinary v => flagConstant m (fun t => (Real.exp (v.value t) : ℂ))

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {D : RealFlagCoordinates F n b}

/-- The exact charge shift `P = exp (-(Q - q))` of a flag substitution, never
Taylor-altered through the unit parts. Source: `06-additive.tex:1221–1227`. -/
def formalCharge (A : PrimitiveFlagMap model D) : FlagArray m n b :=
  formalDecay D (A.clockExpression 1) * formalGrowth D (A.clockExpression 0)

/-- Terminal coefficient data of the damped additive passage, fixed before any
flag chart: a common denominator `d` for the rational powers, and for every
ambient derivative word and lateral sign the coefficient functions of the
bounded arguments. For a large inner clock the index is the charge `n`, a
prefactor `q^{a/d} Q^{b/d} (log q)^e (log Q)^f` and the powers of the seven
small arguments `(q/Q)^{1/d}`, `Q^{-1/d}`, `q^{-1/d}`, `(q/Q)^{1/d} log (Q/q)`,
`Q^{-1/d} log Q`, `Q^{-1/d} log q`, `q^{-1/d} log q`; for a bounded inner clock
the coefficient also reads the inner clock, the prefactor is
`Q^{b/d} (log Q)^f` and the small arguments are `Q^{-1/d}`, `Q^{-1/d} log Q`.
Source: `06-additive.tex:1173–1434`. -/
structure AdditiveATerminalData (a : ℕ) where
  denominator : ℕ
  denominator_pos : 0 < denominator
  large : List (Fin a) → Bool → ℕ → ℤ × ℤ × ℕ × ℕ → (Fin 7 → ℕ) → Space a → ℂ
  bounded : List (Fin a) → Bool → ℕ → ℤ × ℕ → (Fin 2 → ℕ) → ℝ → Space a → ℂ

namespace AdditiveATerminalData

variable (X : AdditiveATerminalData a) (A : PrimitiveFlagMap model D)

/-- The rational power `q^{j/d}` of the inner clock. -/
def innerPower (j : ℤ) : FlagArray m n b :=
  formalClockPower D ((j : ℝ) / X.denominator) (A.clockExpression 0)

/-- The rational power `Q^{j/d}` of the outer clock. -/
def outerPower (j : ℤ) : FlagArray m n b :=
  formalClockPower D ((j : ℝ) / X.denominator) (A.clockExpression 1)

/-- The seven small arguments for a large inner clock. -/
def largeGenerator : Fin 7 → FlagArray m n b :=
  ![X.innerPower A 1 * X.outerPower A (-1),
    X.outerPower A (-1),
    X.innerPower A (-1),
    X.innerPower A 1 * X.outerPower A (-1) *
      (formalClockLog D (A.clockExpression 1) - formalClockLog D (A.clockExpression 0)),
    X.outerPower A (-1) * formalClockLog D (A.clockExpression 1),
    X.outerPower A (-1) * formalClockLog D (A.clockExpression 0),
    X.innerPower A (-1) * formalClockLog D (A.clockExpression 0)]

/-- The two small arguments for a bounded inner clock. -/
def boundedGenerator : Fin 2 → FlagArray m n b :=
  ![X.outerPower A (-1), X.outerPower A (-1) * formalClockLog D (A.clockExpression 1)]

/-- The formal monomial of one large-clock index. -/
def largeMonomial (p : ℕ × (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ)) : FlagArray m n b :=
  formalCharge A ^ p.1 * X.innerPower A p.2.1.1 * X.outerPower A p.2.1.2.1 *
    formalClockLog D (A.clockExpression 0) ^ p.2.1.2.2.1 *
    formalClockLog D (A.clockExpression 1) ^ p.2.1.2.2.2 *
    ∏ g, X.largeGenerator A g ^ p.2.2 g

/-- The formal monomial of one bounded-clock index. -/
def boundedMonomial (p : ℕ × (ℤ × ℕ) × (Fin 2 → ℕ)) : FlagArray m n b :=
  formalCharge A ^ p.1 * X.outerPower A p.2.1.1 *
    formalClockLog D (A.clockExpression 1) ^ p.2.1.2 *
    ∏ g, X.boundedGenerator A g ^ p.2.2 g

/-- The coefficient germs of a large inner clock. -/
def largeGerm (word : List (Fin a)) (sign : Bool) (p : ℕ × (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ)) :
    ComplexOrdinaryGerm b :=
  ordinaryGermAt b fun t => X.large word sign p.1 p.2.1 p.2.2 (A.boundedArguments t)

/-- The coefficient germs of a bounded inner clock with ordinary value `v`. -/
def boundedGerm (v : BoundedOrdinaryInput D.ordinaryDomain) (word : List (Fin a)) (sign : Bool)
    (p : ℕ × (ℤ × ℕ) × (Fin 2 → ℕ)) : ComplexOrdinaryGerm b :=
  ordinaryGermAt b fun t => X.bounded word sign p.1 p.2.1 p.2.2 (v.value t) (A.boundedArguments t)

end AdditiveATerminalData

/-- The canonical terminal array of a flag substitution and ambient derivative
word, on both lateral signs. Source: `06-additive.tex:1253–1434,1713–1748`. -/
def additiveATerminalArray (X : AdditiveATerminalData a) (A : PrimitiveFlagMap model D)
    (word : List (Fin a)) : PairedArray m n b := fun sign =>
  match A.clockExpression 0 with
  | .primary _ => germSum (X.largeGerm A word sign) (X.largeMonomial A)
  | .ordinary v => germSum (X.boundedGerm A v word sign) (X.boundedMonomial A)

/-- The terminal data are regular on a flag substitution: the unit parts of
its primary clocks have summable powers, a bounded inner clock is positive at
the limiting ordinary point, the coefficient-weighted terminal families are
summable and every coefficient composition is analytic there. -/
structure AdditiveATerminalRegular (X : AdditiveATerminalData a) (A : PrimitiveFlagMap model D)
    (word : List (Fin a)) : Prop where
  unit_summable : ∀ j r, A.clockExpression j = .primary r →
    ArraySummable fun i : ℕ => primaryUnitPart D (A.primary r) ^ i
  inner_positive : ∀ v, A.clockExpression 0 = .ordinary v → 0 < v.value b
  large_summable : ∀ r, A.clockExpression 0 = .primary r → ∀ sign : Bool,
    ArraySummable fun p => CoefficientArray.constantHom m _ (X.largeGerm A word sign p) *
      X.largeMonomial A p
  bounded_summable : ∀ v, A.clockExpression 0 = .ordinary v → ∀ sign : Bool,
    ArraySummable fun p => CoefficientArray.constantHom m _ (X.boundedGerm A v word sign p) *
      X.boundedMonomial A p
  large_analytic : ∀ r, A.clockExpression 0 = .primary r →
    ∀ (sign : Bool) (p : ℕ × (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ)),
    AnalyticAt ℝ (fun t => X.large word sign p.1 p.2.1 p.2.2 (A.boundedArguments t)) b
  bounded_analytic : ∀ v, A.clockExpression 0 = .ordinary v →
    ∀ (sign : Bool) (p : ℕ × (ℤ × ℕ) × (Fin 2 → ℕ)),
    AnalyticAt ℝ (fun t => X.bounded word sign p.1 p.2.1 p.2.2 (v.value t) (A.boundedArguments t)) b

section Conditions

variable {S : AdditiveASpec}

/-- The bounded arguments of the closed input box of a certificate: both clock
slots erased, every other slot within its closed bound. -/
def additiveABoundedClosure (C : AdditiveACertificate K S) : Set (Space a) :=
  {y | (C.layout y).1 = 0 ∧ (C.layout y).2.1 = 0 ∧ |(C.layout y).2.2.1| ≤ C.amplitude ∧
    ‖(C.layout y).2.2.2.1‖ ≤ C.amplitude ∧ |(C.layout y).2.2.2.2.1| ≤ C.amplitude ∧
    ‖(C.layout y).2.2.2.2.2 - S.parameterCenter‖ ≤ C.parameterSlack}

/-- Admissible terminal data of a certificate: finitely many prefactors at each
charge, and coefficient functions analytic on the closed bounded box (and, for a
bounded inner clock, at every clock value beyond the threshold).
Source: `06-additive.tex:1173–1252`. -/
structure AdditiveATerminalData.Admissible (X : AdditiveATerminalData a)
    (C : AdditiveACertificate K S) : Prop where
  large_prefactors : ∀ word sign n, {π | ∃ κ, X.large word sign n π κ ≠ 0}.Finite
  bounded_prefactors : ∀ word sign n, {π | ∃ κ, X.bounded word sign n π κ ≠ 0}.Finite
  large_analytic : ∀ word sign n π κ, ∀ y ∈ additiveABoundedClosure C,
    AnalyticAt ℝ (X.large word sign n π κ) y
  bounded_analytic : ∀ word sign n π κ (q : ℝ), C.threshold ≤ q → ∀ y ∈ additiveABoundedClosure C,
    AnalyticAt ℝ (fun z : ℝ × Space a => X.bounded word sign n π κ z.1 z.2) (q, y)

end Conditions

end Hilbert16.AdditiveA
