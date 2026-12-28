import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.AnalyticCoefficientGerm
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.AnalyticCoefficientPositive
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.AnalyticCoefficientSupport
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.AnalyticCoefficientZero
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Analytic substitution as a positive paired coefficient array

The actual finite colored Taylor sum is an analytic ordinary germ at each
exponent. Its support satisfies the successive-prefix condition, without
requiring finite lexicographic initial segments.
Source: `04-calculus.tex:245–285,623–652`.
-/

noncomputable section

namespace Hilbert16.AnalyticOperations.OrdinaryData

open Hilbert16.Blueprint Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- The analytic coefficient is an element of the ordinary analytic-germ ring. -/
def analyticCoefficient (H : RegularOperation A B) (sign : Bool)
    (ν : Retest.FlagExponent m) : ComplexOrdinaryGerm b :=
  ⟨analyticCoefficientSum H sign ν, packetAnalyticCoefficient_analytic H sign ν⟩

/-- The formal analytic output retains both signs and the exact finite sum. -/
def analyticFormalArray (H : RegularOperation A B) : PairedArray m n b :=
  fun sign =>
    { coeff := analyticCoefficient H sign
      prefixLeftFinite := (packetAnalyticCoefficient_prefix H sign).mono
        (fun ν hν => fun hz => hν (Subtype.ext hz)) }

/-- Every coefficient is exactly the requested colored Taylor sum. -/
theorem analyticFormalArray_formula (H : RegularOperation A B)
    (sign : Bool) (ν : Retest.FlagExponent m) :
    (((analyticFormalArray H sign).coeff ν : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) =
      analyticCoefficientSum H sign ν := rfl

/-- Strict-positive Taylor increments produce a positive paired array. -/
theorem analyticFormalArray_positive (H : RegularOperation A B) :
    (analyticFormalArray H).IsPositive :=
  fun sign ν hν => Subtype.ext (packetAnalyticCoefficient_negative H sign ν hν)

/-- Its exponent-zero coefficient is the actual ordinary limiting operation. -/
theorem analyticFormalArray_zero (H : RegularOperation A B) (sign : Bool) :
    (((analyticFormalArray H sign).coeff 0 : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) =
      ((fun t : Space n => H.value (ordinaryLimitTuple B (fun j => (t j : ℂ)))) :
        Germ (𝓝 b) ℂ) :=
  packetAnalyticCoefficient_zero H sign

end Hilbert16.AnalyticOperations.OrdinaryData
