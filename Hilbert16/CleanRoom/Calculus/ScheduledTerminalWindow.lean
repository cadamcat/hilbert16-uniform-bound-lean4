import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularScheduledRoomTransport
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalPhase
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalPlacement
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalRoom
import Hilbert16.Separation.TerminalRequestAt
/-! # Fitting the terminal comparison to the joint window

Restrict the recorded answers to the common ordinary room and
angular ceiling. The new terminal request has the very same labels,
uses, and transitions as the old one.
Source: `03-separation.tex:91–112,142–172,1065–1166,1335–1354`,
`04-calculus.tex:34–77,223–241,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open private ScheduledPhaseSelection.cast_answer ScheduledPrefix.parent_mem
  from Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ} {ell : Space m}
  {P P' : ScheduledScalarData carrier Out growth} {seed : P.Answer}

theorem ScheduledTerminalVisit.seed_mem (visit : ScheduledTerminalVisit P seed ell) :
    seed ∈ visit.answers := by
  classical
  exact Finset.mem_insert_of_mem visit.chain.seed_mem

set_option maxHeartbeats 3000000 in
def ScheduledTerminalVisit.onWindow (visit : ScheduledTerminalVisit P seed ell)
    (map : P.Answer → P'.Answer) (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (working : ∀ h ∈ visit.answers, P'.working (map h) = scheduledWindowRequest O cap positive (P.working h))
    (inside : ∀ h ∈ visit.answers, O.larger ⊆ (P.working h).ordinary.larger) :
    { T : ScheduledTerminalVisit P' (map seed) ell //
      ∀ h ∈ T.answers, ∃ original ∈ visit.answers, map original = h } := by
  classical
  have previous (h) (used : h ∈ visit.chain.answers) : h ∈ visit.answers := Finset.mem_insert_of_mem used
  have last : visit.finish.answer ∈ visit.answers := Finset.mem_insert_self _ _
  have parent := previous _ (ScheduledPrefix.parent_mem visit.chain)
  let earlier := visit.chain.onWindow map O cap positive (fun h mem => working h (previous h mem))
    (fun h mem => inside h (previous h mem))
  let p := packetLastBand Out
  let ask (R : PacketRequest m n k b) := terminalRequestAt Out R p ell (ell p) R.ordinary
  have asks : ask (P'.working (map visit.parent)) =
      scheduledWindowRequest O cap positive (ask (P.working visit.parent)) := by
    rw [working _ parent]
    rfl
  let next := visit.finish.onWindow (map visit.parent) (map visit.finish.answer) O cap positive
    (working _ parent) (working _ last) (inside _ parent)
  let finish : ScheduledPhaseSelection P' (map visit.parent) (ask (P'.working (map visit.parent))) := asks.symm ▸ next
  have same : finish.answer = map visit.finish.answer := ScheduledPhaseSelection.cast_answer asks.symm next
  let T : ScheduledTerminalVisit P' (map seed) ell := ⟨map visit.parent, earlier.val, finish⟩
  refine ⟨T, fun h selected => ?_⟩
  change h ∈ insert finish.answer earlier.val.answers at selected
  rcases Finset.mem_insert.mp selected with final | prior
  · exact ⟨visit.finish.answer, last, same.symm.trans final.symm⟩
  obtain ⟨old, mem, eq⟩ := earlier.property h prior
  exact ⟨old, previous _ mem, eq⟩

#print axioms ScheduledTerminalVisit.onWindow

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
