import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Tools.JointLawContextAngularCut
import Hilbert16.CleanRoom.Tools.JointLawContextLowerTaylor
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawReplyJets
import Hilbert16.CleanRoom.Tools.JointLawResponseGeometryOrder
import Hilbert16.CleanRoom.Tools.JointLawSourceAdvanceCommonCut
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvance
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # High-order source rooms inside the admitted native response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.InversePackets.DatumEstimates
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {N q R : PacketRequest m n k b} {ι : Type}

/-- The selected native context evaluation and the high-order angular
source prepared on its smaller rooms. The high-order source still
starts at the original numerical cut after the native restriction.
Source: 03-separation.tex:91–112,142–172,187–205,1211–1218;
04-calculus.tex:34–77,95–127,223–241,695–713. -/
structure CommonCutNativeSource (V : RoomComplexPathSupply C D) (q : PacketRequest m n k b)
    (A : ControlledPacketTests F b R ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)) where
  native : ControlledPacketTests F b (D.plan q).working ι
  evaluation : ∀ i, PacketEvaluation C (native.test i)
  bounds : UniformPacketBounds native evaluation
  accepted : V.evaluations.accepts q ι native evaluation
  room : V.rooms.familyRoom q ι native
  nativeTaylor : Nonempty (OrdinaryTaylorControl native (D.plan q).working.taylorOrder)
  covers : native.Covers (D.plan q).comparisons
  rates : CommonFar native native.threshold
  nativeInput : ∀ i, (A.test i).SameInputs (native.test i)
  nativeReference : ∀ i, (A.test i).ordinary.real_reference = (native.test i).ordinary.real_reference
  family : ControlledPacketTests F b R ι
  flags : ∀ i, PacketFlagEvaluation C (family.test i)
  angular : family.InAngularRooms
  taylor : Nonempty (OrdinaryTaylorControl family R.taylorOrder)
  guard : RateThreshold m
  advance : FlagSourceStartAdvance seed flags guard
  sourceReference : ∀ i, (A.test i).ordinary.real_reference = (family.test i).ordinary.real_reference
  later : ∀ i, (A.test i).geometry.commonStart ≤ (family.test i).geometry.commonStart
  starts : ∀ i, (family.test i).geometry.commonStart = (native.test i).geometry.commonStart
  inside : ∀ i sign j, ((family.test i).geometry.room sign j).domain ⊆ ((native.test i).geometry.room sign j).domain
  contours : ∀ i sign j, ((family.test i).geometry.room sign j).good = ((native.test i).geometry.room sign j).good ∧
    ((family.test i).geometry.room sign j).side = ((native.test i).geometry.room sign j).side
  marks : ∀ i sign j, (flags i).lift sign j = (evaluation i).lift sign j

end Hilbert16.CleanRoom.JointGrowth
