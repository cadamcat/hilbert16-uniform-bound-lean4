import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.ReservedWindowCoupledChild
import Hilbert16.CleanRoom.Calculus.ReservedWindowMeasuredDonor
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Measure zero siblings on the actual coupled window replies -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation JointGrowth Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}
  {p : Fin m} {ell : Space m}

/-- The compact strip and the evaluated bounds are retained on the
chosen tail of the prefix. -/
theorem WorkingPrefixTail.windowTracked {P Q : TerminalWorkingPrefix D p ell} {N : ℕ}
    (tail : WorkingPrefixTail P Q N)
    (held : WindowTrackedFamily V near growth P.source.family P.source.evaluation) :
    WindowTrackedFamily V near growth Q.source.family Q.source.evaluation := by
  rcases P with ⟨R, old, coupling, window, certified⟩
  rcases Q with ⟨W, next, coupling', window', certified'⟩
  have request := tail.request
  dsimp only at request
  subst W
  have same := eq_of_heq tail.source
  dsimp only at same
  subst next
  exact held.reindex (fun i => i + N)

namespace JointGrowth.OwnAnswers

variable {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

private theorem certified_window_tails
    (laterFamilies : (H).LaterFamilies) (targets : (H).TargetFamilies) (probes : (H).ProbesAndAims)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (focus : TerminalWorkingPrefix ((H).datum regime laterFamilies targets probes order coherence) p ell)
    (held : WindowTrackedFamily V near growth focus.source.family focus.source.evaluation) :
    ∀ n : ℕ, ((H).datum regime laterFamilies targets probes order coherence).uniform_forward_anchors.certified
      focus.request (focus.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)) := by
  obtain ⟨answer, request, _⟩ := focus.certified
  exact fun n => ⟨answer, request, held.reindex (fun i => i + n)⟩

/-- Measure the chosen zero sibling on a coupled answer. The same
tail of the parent still carries the evaluated ordinary strips,
so the next sibling can be selected on that tail.
Source: `03-separation.tex:91–112,1236–1287,1335–1427`; `04-calculus.tex:40–77,504–532`. -/
theorem measureZeroChild_of_coupledWindow
    (laterFamilies : (H).LaterFamilies) (targets : (H).TargetFamilies) (probes : (H).ProbesAndAims)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (focus : TerminalWorkingPrefix ((H).datum regime laterFamilies targets probes order coherence) p ell)
    {c : ℝ} {hp : p.val + 1 < m}
    (donor : TerminalWorkingPrefix ((H).datum regime laterFamilies targets probes order coherence)
      ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (step : CalculationStep focus.source donor.source)
    (exactFocus : focus.source.Exact)
    (held : WindowTrackedFamily V near growth focus.source.family focus.source.evaluation)
    (donorHeld : WindowTrackedFamily V near growth donor.source.family donor.source.evaluation)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    {parentBound donorBound : ℝ}
    (parentClock : ClockValuesAtMost focus.coupling.control.far.threshold parentBound)
    (controlClock : ClockValuesAtMost donor.coupling.control.far.threshold donorBound)
    (packetClock : ClockValuesAtMost donor.coupling.coupled.bounds.threshold donorBound)
    (inner : ∀ h, ClockValuesAtMost (donor.coupling.control.inner_proxies h).far.threshold donorBound ∧
      (donor.coupling.control.inner_proxies h).offset = 0) :
    let D := (H).datum regime laterFamilies targets probes order coherence
    ∃ (M : ℕ) (Q : TerminalWorkingPrefix D p ell) (_ : WorkingChildUpgrade Q c),
      WorkingPrefixTail focus Q M ∧ WindowTrackedFamily V near growth Q.source.family Q.source.evaluation := by
  obtain ⟨M, Q, upgrade, _, _, tail, _, _, _, _, _⟩ := focus.measure_answeredZeroChild_on_rates c hp donor
    step exactFocus
    (certified_window_tails laterFamilies targets probes order coherence focus held)
    (certified_window_tails laterFamilies targets probes order coherence donor donorHeld)
    regime (fun q => (donorHeld.explicit q).tuned.follows) zero parentClock controlClock packetClock
    (fun h => (inner h).1) (fun h => (inner h).2)
  exact ⟨M, Q, upgrade, tail, tail.windowTracked held⟩

#print axioms measureZeroChild_of_coupledWindow

end JointGrowth.OwnAnswers

end Hilbert16.CleanRoom
