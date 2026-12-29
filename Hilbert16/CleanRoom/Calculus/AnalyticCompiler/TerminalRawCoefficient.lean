import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.TerminalFormulaRooms
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalWordSupports
/-! # The actual terminal raw word sum and the formal analytic coefficient -/

noncomputable section

namespace Hilbert16.AnalyticOperations.OrdinaryData

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- The original factorial, ordered operation derivative and ordinary
input coefficient product for one terminal colored word. -/
def terminalCoefficientTerm (H : RegularOperation A B) (sign : Bool)
    (word : List (Retest.FlagExponent m)) (color : Fin word.length → Fin s)
    (x : ComplexSpace n) : ℂ :=
  (1 / (word.length.factorial : ℂ)) *
    analyticCoordinateJet (List.ofFn color) H.value (ordinaryLimitTuple B x) *
      ∏ q : Fin word.length,
        ((A.core (color q)).coefficient sign (exponentCoordinates m (word.get q))).value x

end Hilbert16.AnalyticOperations.OrdinaryData
