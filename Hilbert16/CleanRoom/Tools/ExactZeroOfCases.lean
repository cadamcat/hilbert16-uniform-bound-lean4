import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactExport
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionDispatch
import Hilbert16.CleanRoom.Tools.RecursionMatchedCases
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # The exact chart from the open cases of simultaneous elimination

The initial scalar is resolved by the exact assertion at its own
starting chart. All cases of the two inductions are supplied except
the three center alternatives named in the hypotheses, the formula
calculus, and the replay on an enlarged initial chart.
Source: `05-elimination.tex:618–708,710–1036,1098–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}

/-- The exact zero chart exists once the formula calculus, the replay
on every refined initial chart and the three higher-order center cases
are available for the prepared scalar.
Source: `05-elimination.tex:618–708,710–1036,1098–1125`. -/
theorem exact_zero_of_matched_cases (positive : P.Positive) (source : RootCertificate P A)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests source.prepared)
    (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure source.prepared)
    (replay : ∀ (I J : Endpoint source.prepared) (p : Retention I.first J), RetestAlong I J p)
    (bounded : BoundedWithLower source) (unbounded : Unbounded source)
    (thickness : Thickness source) : Nonempty (ExactZeroChart P A) := by
  by_cases immediate : P.core.tree.array.IsZero ∨ n = 0
  · exact exact_immediate source positive zero immediate
  · exact exact_of_recursion source positive record zero
      (recursion_of_matched_cases source record recorded calculus replay bounded unbounded thickness)

#print axioms exact_zero_of_matched_cases

end Hilbert16.CleanRoom.InductionCases
