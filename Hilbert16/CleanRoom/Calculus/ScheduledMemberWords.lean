import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordCoherence
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedNativeHistories
import Hilbert16.CleanRoom.Calculus.ScheduledMemberHistories
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.ScheduledWordInitial
import Hilbert16.CleanRoom.Calculus.ScheduledWordStores
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The recorded derivative histories of a marked occurrence

For each retained derivative the native service is used on the chart
and the actual answer data of that derivative, at the same coherence
order as the original member.
Source: `03-separation.tex:91–112,142–147,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,356–402,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C} {ctx : PacketData K}

theorem ScheduledMarkedNativeHistories.of_nativeService (hm : 0 < m)
    (M : ScheduledWordData V C) (selected : M.Selected) (inside : C.realDomain ⊆ K.realDomain)
    (side : D.carrier.sidePower ≤ V.power) (service : ChartWindowService V)
    (order : ℕ) (coherent : ∀ plan : ∀ R, PlannedPacketRequest C R, PacketCoherence C order plan)
    (carrier : ctx.carrier = V.carrier) (carried : CarriedHistories ctx ctx.availability)
    (rate : ctx.uniform_forward_anchors.rateConstant = 2)
    (native : ∀ depth : RayDepth V.chart,
      (∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
        RealNeighbourhood V.chart U ∧ (∀ j, 0 < ceiling j) ∧
        ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
          (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
          WindowServesRoomsWith V.chart V.mark V.order V.power U depth jets Q) →
      ∀ w : List (ComplexDerivativeSlot (n + k)),
        let word := scheduledWordData hm D M w
        let chart := scheduledWordChart M inside hm D w
        word.answers.NativeService word.shapes word.selected chart rfl rfl rfl depth ctx) :
    ScheduledMarkedNativeHistories V D hm := by
  apply ScheduledMarkedNativeHistories.of_windows hm M selected inside side service
  intro depth windows w
  let word := scheduledWordData hm D M w
  let chart := scheduledWordChart M inside hm D w
  have regime : PacketRegimeWitness (word.atoms word.selected).core :=
    word.core.symm ▸ (retainedWordPacket hm C D w).2.regime
  have restricted : (word.atoms word.selected).core.realDomain ⊆ K.realDomain := by
    rw [word.core]
    exact (retainedWordRestriction hm C D w).real_subset.trans inside
  have wordOrder : ∀ plan : ∀ R, PlannedPacketRequest (word.atoms word.selected).core R,
      PacketCoherence (word.atoms word.selected).core order plan := by
    rw [word.core]
    exact retainedWordPacket_coherence hm D coherent w
  exact word.answers.fittedStores (M.initial_word selected D hm w) word.shapes word.selected chart rfl rfl rfl
    depth regime restricted order wordOrder carrier carried rate (native depth windows w)

#print axioms ScheduledMarkedNativeHistories.of_nativeService

end Hilbert16.CleanRoom.Route
