import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularNativeMarkedData
import Hilbert16.CleanRoom.Calculus.AngularPreparedRetainedSeam
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordCoherence
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFixedWindowHistory
import Hilbert16.CleanRoom.Calculus.SelectedSharedPreparedList
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Marked histories of retained words at the initial chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}
  {near : Set (ComplexSpace n)}

set_option maxHeartbeats 4500000 in
/-- Each derivative word uses the old coherence order and the actual
marks of the same chart. Where a single room serves all orders, the
capped answers of each retained occurrence supply the native histories.
Source: `03-separation.tex:91–112,142–147,1211–1255,1335–1354`;
`04-calculus.tex:42–77,223–241,356–402,494–537,662–673`. -/
theorem PreparedMarkedNativeSchedules.of_commonRoom (hm : 0 < m)
    (M : SelectedPreparedMember V C) (inside : C.realDomain ⊆ K.realDomain)
    (side : D.carrier.sidePower ≤ V.power)
    (order : ℕ) (coherent : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R,
      PacketCoherence C order plan)
    (service : RoomService V near)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ),
        WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    PreparedMarkedNativeSchedules V D hm := by
  refine ⟨side, M, inside, ?_⟩
  intro w sign p nonterminal α word chart reachable negative
  have regime : PacketRegimeWitness (word.atoms word.selected).core :=
    word.core.symm ▸ (retainedWordPacket hm C D w).2.regime
  have wordOrder : ∀ plan : ∀ R : PacketRequest m n k b,
      PlannedPacketRequest (word.atoms word.selected).core R,
      PacketCoherence (word.atoms word.selected).core order plan := by
    rw [word.core]
    exact retainedWordPacket_coherence hm D coherent w
  have room : RoomService chart near := ⟨service.neighbourhood, service.slow, service.rooms⟩
  exact word.answers.certifiedNegativeLabelSchedule_of_commonRoom word.shapes word.selected
    chart rfl rfl rfl regime order wordOrder room window backgrounds sign p nonterminal α reachable negative

#print axioms PreparedMarkedNativeSchedules.of_commonRoom

end Hilbert16.CleanRoom.Route
