import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The common frame of a retained derivative word

The derivative restrictions keep the chart's served real room, marks and side
power. Source: `04-calculus.tex:223–241,356–402,623–652`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.EliminationCharts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected word restricts the original core. -/
def retainedWordRestriction (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C) :
    ∀ w : List (ComplexDerivativeSlot (n + k)), PacketRestriction C (retainedWordPacket hm C D w).1
  | [] => PacketRestriction.refl C
  | slot :: w => packetRestriction_comp (retainedWordRestriction hm C D w)
      (retainedKept hm (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 slot).restriction

theorem retainedWordPacket_freeDomain (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C) :
    ∀ w : List (ComplexDerivativeSlot (n + k)), (retainedWordPacket hm C D w).1.freeDomain = C.freeDomain
  | [] => rfl
  | slot :: w => (retainedKept hm (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 slot).free_domain.trans
      (retainedWordPacket_freeDomain hm C D w)

/-- The packet of the word is a member of its original frame. -/
def retainedWordAtom (hm : 0 < m) (P : FrameAtom C) (D : PacketData P.core)
    (w : List (ComplexDerivativeSlot (n + k))) : FrameAtom C :=
  let cut := retainedWordRestriction hm P.core D w
  ⟨(retainedWordPacket hm P.core D w).1, cut.backgroundAtlas.trans P.backgroundAtlas_frame,
    cut.background.trans P.background_frame, cut.logarithm.trans P.logarithm_frame,
    cut.lift.trans P.realLift_frame, (retainedWordPacket_freeDomain hm P.core D w).trans P.freeDomain_frame⟩

/-- The word packet is served by the original chart read on the restricted core. -/
def retainedWordChart (hm : 0 < m) (V : ServedChart C) (D : PacketData C)
    (w : List (ComplexDerivativeSlot (n + k))) : ServedChart (retainedWordPacket hm C D w).1 :=
  V.restrict (retainedWordRestriction hm C D w)

theorem retainedWordChart_roomService (hm : 0 < m) (V : ServedChart C) (D : PacketData C)
    (w : List (ComplexDerivativeSlot (n + k))) {near : Set (ComplexSpace n)} (service : RoomService V near) :
    RoomService (retainedWordChart hm V D w) near :=
  ⟨service.neighbourhood, service.slow, service.rooms⟩

theorem retainedWordChart_oneCeiling (hm : 0 < m) (V : ServedChart C) (D : PacketData C)
    (w : List (ComplexDerivativeSlot (n + k))) {near : Set (ComplexSpace n)} (one : OneCeilingRooms V near) :
    OneCeilingRooms (retainedWordChart hm V D w) near := one

theorem retainedWordChart_carries (hm : 0 < m) (V : ServedChart C) (D : PacketData C)
    (w : List (ComplexDerivativeSlot (n + k))) {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} (carried : V.carrier.Carries A) :
    (retainedWordChart hm V D w).carrier.Carries A := carried

#print axioms retainedWordAtom
#print axioms retainedWordChart_roomService
#print axioms retainedWordChart_carries

end Hilbert16.CleanRoom.JointGrowth
