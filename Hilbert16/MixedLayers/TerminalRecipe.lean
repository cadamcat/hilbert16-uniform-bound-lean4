import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.Retest.ArrayAlgebra
/-!
# Terminal recipes of mixed passages

Along a flag substitution the two clocks `L, W` of a mixed passage are exact
affine combinations of flag scales with bounded ordinary parts. Every
terminal coefficient construction of the three ratio regimes (residues of
the exact convolution formula with analytic cluster functions, retired
meromorphic ratio coefficients, full-ring chart coefficients) is a countable
sum of analytic functions of the bounded arguments and of the ordinary clock
parts, times formal monomials in the two clocks: the exact affine
exponentials `exp (-(α L + β W))`, powers of the clocks and of their
inverses, and powers of the detuning `H = W - c L` and of its inverse. The
recipe is fixed before the flag: it depends on the rate lists, the field, the
kernel and the derivative, and on the ratio regime only through data that
every retest preserves: which clock has the earlier leading node, the two
leading coefficients, and whether the two clock vectors are proportional.

Source: `08-mixed.tex:65–95,100–150,1138–1166,1366–1408`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

/-- The first node at which a coefficient vector does not vanish (`⊤` for zero). -/
def leadIndex {m : ℕ} (c : Space m) : WithTop (Fin m) := by
  classical
  exact (Finset.univ.filter fun i => c i ≠ 0).min

/-- The coefficient at the leading node (zero for the zero vector). -/
def leadValue {m : ℕ} (c : Space m) : ℝ :=
  (leadIndex c).elim 0 c

/-- Retest-invariant ratio data of a mixed substitution: the comparison of the
leading nodes of the two clocks, their leading coefficients, and whether the
two clock vectors are proportional (the detuning is then ordinary).
Source: `08-mixed.tex:65–95,100–150`. -/
structure MixedRegime where
  order : Ordering
  leading : Fin 2 → ℝ
  proportional : Bool

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {model : PrimitiveCertificate K}

/-- The ratio data of a flag substitution, read from the clock coefficient vectors. -/
def mixedRegime (A : PrimitiveFlagMap model D) : MixedRegime := by
  classical
  exact
    { order := compare (leadIndex (clockCoefficient (A.clockExpression 0)))
        (leadIndex (clockCoefficient (A.clockExpression 1)))
      leading := fun j => leadValue (clockCoefficient (A.clockExpression j))
      proportional := decide (clockCoefficient (A.clockExpression 1) =
        (leadValue (clockCoefficient (A.clockExpression 1)) /
          leadValue (clockCoefficient (A.clockExpression 0))) •
            clockCoefficient (A.clockExpression 0)) }

/-- A formal monomial in the two clocks `L = q₀`, `W = q₁`:
`exp (-(rate₀ L + rate₁ W)) · L^p₀ W^p₁ · L^(-r₀) W^(-r₁) · H^s · H^(-u)` with
the detuning `H = W - slope · L`. Source: `08-mixed.tex:65–95,321–330,1146–1150`. -/
structure MixedMonomial where
  rate : Fin 2 → ℝ
  clockPower : Fin 2 → ℕ
  inversePower : Fin 2 → ℕ
  slope : ℝ
  detuningPower : ℕ
  inverseDetuningPower : ℕ

/-- The formal detuning `W - c L` of a flag substitution. -/
def formalDetuning (A : PrimitiveFlagMap model D) (c : ℝ) : FlagArray m n b :=
  formalClock D (A.clockExpression 1) -
    flagConstant m (fun _ => (c : ℂ)) * formalClock D (A.clockExpression 0)

/-- The formal array of a mixed monomial along a flag substitution. -/
def mixedMonomialArray (A : PrimitiveFlagMap model D) (μ : MixedMonomial) : FlagArray m n b :=
  (formalDecayRate D (A.clockExpression 0) (μ.rate 0) *
      formalDecayRate D (A.clockExpression 1) (μ.rate 1)) *
    (formalClock D (A.clockExpression 0) ^ μ.clockPower 0 *
      formalClock D (A.clockExpression 1) ^ μ.clockPower 1) *
    (Ring.inverse (formalClock D (A.clockExpression 0)) ^ μ.inversePower 0 *
      Ring.inverse (formalClock D (A.clockExpression 1)) ^ μ.inversePower 1) *
    (formalDetuning A μ.slope ^ μ.detuningPower *
      Ring.inverse (formalDetuning A μ.slope) ^ μ.inverseDetuningPower)

/-- A flag-independent terminal recipe for one ambient derivative: on each
lateral side a countable family of terms, each an analytic function of the
bounded arguments and of the ordinary parts of the two clocks, times a formal
mixed monomial. Source: `08-mixed.tex:1366–1408`. -/
structure MixedTerminalRecipe (a : ℕ) where
  coefficient : Bool → ℕ → Space a → ℝ → ℝ → ℂ
  monomial : Bool → ℕ → MixedMonomial

/-- The ordinary function of one term along a flag substitution. -/
def mixedTermFunction (ρ : MixedTerminalRecipe a) (A : PrimitiveFlagMap model D) (sign : Bool)
    (p : ℕ) : Space n → ℂ :=
  fun t => ρ.coefficient sign p (A.boundedArguments t) (clockOrdinary (A.clockExpression 0) t)
    (clockOrdinary (A.clockExpression 1) t)

/-- One term of a recipe along a flag substitution. -/
def mixedTerm (ρ : MixedTerminalRecipe a) (A : PrimitiveFlagMap model D) (sign : Bool) (p : ℕ) :
    FlagArray m n b :=
  flagConstant m (mixedTermFunction ρ A sign p) * mixedMonomialArray A (ρ.monomial sign p)

/-- The canonical terminal array of a mixed passage along one flag
substitution: the recipe of its ratio regime, summed formally.
Source: `08-mixed.tex:453–517,707–770,1000–1225,1366–1408`. -/
def mixedTerminalArray (ρ : MixedRegime → MixedTerminalRecipe a) (A : PrimitiveFlagMap model D) :
    PairedArray m n b :=
  fun sign => flagSum (mixedTerm (ρ (mixedRegime A)) A sign)

/-- A recipe is admissible along a substitution when its terms form summable
families, its term functions are analytic at the limiting ordinary point, and
every detuning that is inverted is a formal unit. -/
structure MixedRecipeAdmissible (ρ : MixedTerminalRecipe a) (A : PrimitiveFlagMap model D) :
    Prop where
  summable : ∀ sign, FlagFamilySummable (mixedTerm ρ A sign)
  analytic : ∀ sign p, AnalyticAt ℝ (mixedTermFunction ρ A sign p) b
  detuning_unit : ∀ sign p, (ρ.monomial sign p).inverseDetuningPower ≠ 0 →
    IsUnit (formalDetuning A (ρ.monomial sign p).slope)

end Hilbert16.MixedLayers
