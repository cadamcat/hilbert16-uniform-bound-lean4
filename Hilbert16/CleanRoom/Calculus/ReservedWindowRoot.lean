import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReservedWindowCalculationEdge
import Hilbert16.CleanRoom.Calculus.TerminalRootClock
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The initial coupling on the realized working root -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R W : PacketRequest m n k b}
  {ell : Space m}

/-- The exact answered root gives the first working prefix of the finite
calculation. Its coupling uses the bounds of the selected family,
with unit source precision and the same rate and gap threshold.
Source: `03-separation.tex:270–294,1211–1224,1335–1354`; `04-calculus.tex:40–77`. -/
theorem TerminalWorkingPrefix.of_answeredRoot
    (S : ControlledHistoryFamily D W)
    (payment : PaysFiniteRequest (firstLeafRootRequest F R ell) W)
    (joinless : W.retainedJoins = ∅) (exactS : S.Exact)
    (certified : D.uniform_forward_anchors.certified W S)
    (rates : SelectedRateEstimates S D.uniform_forward_anchors.growthBound) :
    ∃ P : TerminalWorkingPrefix D C.firstBand ell, P.request = W ∧ HEq P.source S ∧
      P.coupling.control.far.threshold = S.bounds.threshold ∧
      P.coupling.coupled.bounds.threshold = S.bounds.threshold ∧
      P.coupling.control.far.threshold.ClockFree ∧
      P.coupling.coupled.bounds.threshold.ClockFree ∧ P.coupling.coupled.sourcePrecision = 1 := by
  obtain ⟨coupling, precision, bounds, far⟩ :=
    exists_uniform_root_coupling_on_bounds (D := D) payment.refines joinless S exactS
  have window : (2 : ℝ) ≤ W.collarWindowConstant := (le_max_right _ _).trans payment.collar
  exact ⟨⟨W, S, coupling, window, certified⟩, rfl, HEq.rfl, far, bounds,
    far.symm ▸ rates.clockFree, bounds.symm ▸ rates.clockFree, precision⟩

#print axioms TerminalWorkingPrefix.of_answeredRoot

end Hilbert16.CleanRoom
