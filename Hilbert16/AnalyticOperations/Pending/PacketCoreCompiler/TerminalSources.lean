import Hilbert16.AnalyticOperations.FormalArray
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CoefficientRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FormalTree
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketAnalyticCoefficient
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.Retest.FormalArray
/-! # Ordinary terminal sources for analytic substitution -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set Filter
open scoped Topology

private def normalizedOrdinaryCoefficient {n : ℕ} {b : Space n}
    {c : ComplexOrdinaryGerm b} (O : OrdinaryCoefficient n b c) :
    OrdinaryCoefficient n b c := by
  classical
  exact
    { domain := O.domain
      domain_open := O.domain_open
      contains_germ := O.contains_germ
      value := fun x => if c = 0 then 0 else O.value x
      analytic := by
        intro x hx
        by_cases hc : c = 0
        · simpa only [hc, ite_true] using
            (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace n => (0 : ℂ)) x)
        · simpa only [hc, ite_false] using O.analytic x hx
      coefficient_germ := by
        by_cases hc : c = 0
        · simp only [hc, ite_true]
          rfl
        · simpa only [hc, ite_false] using O.coefficient_germ }

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- Select the exact analytic coefficient germ, using the literal zero
function whenever that germ vanishes. The ordinary domain is retained. -/
def analyticTerminalCoefficient (H : RegularPacketOperation A B) (sign : Bool)
    (ν : Space m) : OrdinaryCoefficient n b
      ((analyticFormalArray H sign).coeff (exponentOfCoordinates m ν)) :=
  normalizedOrdinaryCoefficient
    (analyticOrdinaryCoefficient H sign (exponentOfCoordinates m ν))

/-- Normalization does not change the chosen open ordinary domain. -/
theorem analyticTerminalCoefficient_domain (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m) :
    (analyticTerminalCoefficient H sign ν).domain =
      (analyticOrdinaryCoefficient H sign (exponentOfCoordinates m ν)).domain := rfl

/-- A vanishing analytic coefficient has a representative that vanishes
at every ordinary input, including inputs outside its selected domain. -/
theorem analyticTerminalCoefficient_zero (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m)
    (hν : (analyticFormalArray H sign).coeff (exponentOfCoordinates m ν) = 0)
    (x : ComplexSpace n) : (analyticTerminalCoefficient H sign ν).value x = 0 := by
  classical
  simp only [analyticTerminalCoefficient, normalizedOrdinaryCoefficient, hν, ite_true]

/-- Every nonzero coefficient retains the explicit finite colored formula. -/
theorem analyticTerminalCoefficient_nonzero (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m)
    (hν : (analyticFormalArray H sign).coeff (exponentOfCoordinates m ν) ≠ 0) :
    (analyticTerminalCoefficient H sign ν).value =
      analyticCoefficientValue H sign (exponentOfCoordinates m ν) := by
  classical
  funext x
  simp only [analyticTerminalCoefficient, normalizedOrdinaryCoefficient, hν, ite_false]
  rfl

/-- The normalized real restriction is still the exact substitution germ. -/
theorem analyticTerminalCoefficient_germ (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m) :
    ((fun t : Space n => (analyticTerminalCoefficient H sign ν).value
      (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) =
        packetAnalyticCoefficient H sign (exponentOfCoordinates m ν) :=
  (analyticTerminalCoefficient H sign ν).coefficient_germ

/-- The terminal raw function uses only the ordinary inputs and retains
the original determination as its representative. -/
def analyticTerminalSource (H : RegularPacketOperation A B) (sign : Bool)
    (ν : Space m) : LiftedFunction Tag (n + k) :=
  ordinaryLifted Tag k (analyticTerminalCoefficient H sign ν)

/-- A terminal source is independent of every free input. -/
theorem analyticTerminalSource_independent (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m) (node : Fin k → ℕ) (depth : ℕ) :
    (analyticTerminalSource H sign ν).IndependentBefore node depth :=
  ordinaryLifted_independent Tag k (analyticTerminalCoefficient H sign ν) node depth

/-- The terminal raw value is its selected ordinary coefficient value. -/
theorem analyticTerminalSource_identity (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m) (r : Tag) (x : ComplexSpace (n + k)) :
    (analyticTerminalSource H sign ν).value r x =
      (analyticTerminalCoefficient H sign ν).value (fun j => x (Fin.castAdd k j)) := rfl

/-- Terminal raw representatives are holomorphic on their selected rooms. -/
theorem analyticTerminalSource_holomorphic (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m) (r : Tag) :
    AnalyticOnNhd ℂ ((analyticTerminalSource H sign ν).value r)
      ((analyticTerminalSource H sign ν).domain r) := by
  intro x hx
  exact ((analyticTerminalCoefficient H sign ν).analytic (ordinaryProjection x) hx).comp
    ((ordinaryProjectionCLM n k).analyticAt x)

/-- If any successive child of a terminal exponent is absent from the
coefficient tree, the terminal raw function is identically zero. -/
theorem analyticTerminalSource_absent (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m) (j : Fin m)
    (hν : ν j ∉ (analyticPacketTree H).children sign j (PacketLabel.takePrefix ν j))
    (r : Tag) (x : ComplexSpace (n + k)) :
    (analyticTerminalSource H sign ν).value r x = 0 := by
  exact analyticTerminalCoefficient_zero H sign ν
    ((analyticPacketTree H).absent_leaf sign ν j hν) (ordinaryProjection x)

end Hilbert16.AnalyticOperations
