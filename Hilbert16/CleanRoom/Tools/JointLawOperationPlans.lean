import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Choosing operation plans from a jointly estimated list -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {R W : PacketRequest m n k b}

abbrev DatumFamily (Y : Fin t → FrameAtom C) := ∀ e, PacketData (Y e).core

abbrev datumGrowth (D : DatumFamily Y) (e : Fin t) :=
  (D e).uniform_forward_anchors.growthBound

end Hilbert16.CleanRoom.JointGrowth
