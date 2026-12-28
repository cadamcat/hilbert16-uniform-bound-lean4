import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.MatchedStructuralDimensions
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Unit
/-! # The two induction parameters after the calibrated rescaling -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

/-- The outer induction provides every numerical mode at a strictly
smaller ordinary dimension. -/
theorem answer_of_lower (low : lower source X.n) (dim : E.n<X.n)
    (j : Fin (E.d+1)) (mode : Mode) (ask : asks E j mode) : answer E j mode := by
  have previous := low E.n dim E rfl j
  cases mode with
  | zeros => exact previous.1 ask
  | visible δ => exact previous.2.1 δ ask
  | coarse δ => exact previous.2.2 δ ask

/-- After a calibrated square, a smaller ordinary dimension uses
the outer induction. If every independent free input was retained,
the Taylor reading supplies a smaller ordinary order instead. -/
theorem bounded_taylor_dimension_exit {i : Fin (X.d+1)} {p r : ℕ} {mode : Mode}
    (C : Segment X I E) (L : Layout C 0 r) (ok : L.Regular)
    (reading : BoundedTaylorReading E (C.outputSlot i ok.1.slots) p)
    (visibleControl : (∃ δ, mode=.visible δ) → ∀ order : ℕ, ∃ D : PrefixData I,
      L.Controlled D (fun a => min 1 |X.samples i (C.clock a)|) order none)
    (coarseLeading : ∀ δ, mode=.coarse δ →
      Visible (alongFloor δ C.index ok.1.strict) (E.leadingSize (C.outputSlot i ok.1.slots) reading.nonzero))
    (calculus : Packages.FormulaPacketClosure source)
    (high : 1<p) (askX : asks X i mode)
    (low : lower source X.n)
    (smallerOrder : ∀ q<p, atOrder source X.n q)
    (compose : answer E (C.outputSlot i ok.1.slots) (mode.onClock C.index ok.1.strict) → answer X i mode) :
    answer X i mode := by
  let slot := C.outputSlot i ok.1.slots
  let nextMode := mode.onClock C.index ok.1.strict
  have ask := asks_onClock C ok.1 i mode askX
  rcases L.ordinary_dimension_le.1.lt_or_eq with smaller | dim
  · exact compose (answer_of_lower low smaller slot nextMode ask)
  by_cases unit : E.UnitAt slot
  · cases mode with
    | zeros =>
      exfalso
      exact E.no_unit_of_zero slot ask unit
    | visible δ =>
      change VisibleOutput X i
      apply I.reached
      apply E.reached
      exact ⟨C,r,L,ok,unit,visibleControl ⟨δ,rfl⟩⟩
    | coarse δ =>
      exfalso
      exact (unit_visible_of_leading E slot unit reading.nonzero (coarseLeading δ rfl)).not_negligible ask
  · rcases reading.exit high calculus with impossible | ⟨q,hq,small,ord⟩
    · exact (unit impossible).elim
    have act : active E slot nextMode q := by
      refine ⟨ask,hq,ord,unit,?_⟩
      intro δ eq nz
      change mode.onClock C.index ok.1.strict = .coarse δ at eq
      cases mode with
      | zeros => cases eq
      | visible δ' => cases eq
      | coarse δ' =>
        change Mode.coarse (alongFloor δ' C.index ok.1.strict) = .coarse δ at eq
        obtain rfl := Mode.coarse.inj eq
        exact (coarseLeading δ' rfl).not_negligible
    exact compose ((smallerOrder q small) E dim slot nextMode act)

#print axioms answer_of_lower
#print axioms bounded_taylor_dimension_exit

end Hilbert16.CleanRoom.InductionCases
