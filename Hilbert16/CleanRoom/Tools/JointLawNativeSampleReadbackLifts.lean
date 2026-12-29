import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.JointLawNativeSampleInput
import Hilbert16.CleanRoom.Tools.JointLawNativeSampleReadback
/-! # Interpolation at the visible anchors on a shorter native reply -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : RoomComplexPathSupply C D}
  {N q W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The selected numerical reply supplies the native sample input
through its existing acceptance at the visible test and anchor. -/
def NativeSampleReadback.sampleInput (S : NativeSampleReadback V q A seed) :
    NativeSampleInput V q A seed where
  native := S.native
  evaluation := S.evaluation
  accepted := S.accepted
  room := S.room
  taylor := S.taylor
  covers := S.covers
  rates := S.rates
  comparisons := S.comparisons
  free := S.free
  referenceLog := S.referenceLog
  ordinary := S.ordinary
  reference := S.reference
  anchor := S.anchor
  inside := S.inside
  marks := S.marks

end Hilbert16.CleanRoom.JointGrowth
