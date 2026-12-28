import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawClockFreeComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawHighNativeCommonCut
import Hilbert16.CleanRoom.Tools.JointLawSampleOccurrence
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Interpolation from an admitted native evaluation on the same inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : RoomComplexPathSupply C D}
  {N q W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- A native evaluation at the visible input and working anchor.
Its own acceptance supports further sample interpolation. Its visible
rooms and working anchor supply the hypotheses for that interpolation.
Source: 03-separation.tex:91–112,142–172,187–205;
04-calculus.tex:34–77,95–109,663–673,695–713. -/
structure NativeSampleInput (V : RoomComplexPathSupply C D) (q : PacketRequest m n k b)
    (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)) where
  native : ControlledPacketTests F b (D.plan q).working ι
  evaluation : ∀ i, PacketEvaluation C (native.test i)
  accepted : V.evaluations.accepts q ι native evaluation
  room : V.rooms.familyRoom q ι native
  taylor : Nonempty (OrdinaryTaylorControl native (D.plan q).working.taylorOrder)
  covers : native.Covers (D.plan q).comparisons
  rates : CommonFar native native.threshold
  comparisons : ∀ e ∈ native.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  free : ∀ i, (native.test i).path.freeLog = (A.test i).path.freeLog
  referenceLog : ∀ i, (native.test i).path.referenceLog = (A.test i).path.referenceLog
  ordinary : ∀ i, (native.test i).ordinary.value = (A.test i).ordinary.value
  reference : ∀ i, (native.test i).ordinary.real_reference = (A.test i).ordinary.real_reference
  anchor : ∀ i, (native.test i).workingAnchor ≤ (A.test i).workingAnchor
  inside : ∀ i sign j, ((A.test i).geometry.room sign j).domain ⊆ ((native.test i).geometry.room sign j).domain
  marks : ∀ i sign j, (seed i).lift sign j = (evaluation i).lift sign j

end Hilbert16.CleanRoom.JointGrowth
