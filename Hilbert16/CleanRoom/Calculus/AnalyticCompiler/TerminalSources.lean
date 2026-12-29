import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CoefficientRepresentatives
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.FormalTree
/-! # Ordinary terminal sources for analytic substitution -/

noncomputable section

namespace Hilbert16.AnalyticOperations.OrdinaryData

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
  {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- Select the exact analytic coefficient germ, using the literal zero
function whenever that germ vanishes. The ordinary domain is retained. -/
def analyticTerminalCoefficient (H : RegularOperation A B) (sign : Bool)
    (ν : Space m) : OrdinaryCoefficient n b
      ((analyticFormalArray H sign).coeff (exponentOfCoordinates m ν)) :=
  normalizedOrdinaryCoefficient
    (analyticOrdinaryCoefficient H sign (exponentOfCoordinates m ν))

end Hilbert16.AnalyticOperations.OrdinaryData
