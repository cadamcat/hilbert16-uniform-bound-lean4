import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.InitialChartTraceList
import Hilbert16.CleanRoom.Calculus.ShrinkChartBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ConcreteRawRetagging
/-! # The recorded list of a primitive trace

The finite plans and column estimates of a chart dispersal are read on
its exact restricted trace. The constant chart and that member have the
same real domain, so the recorded list may be based at the member.
Source: `04-calculus.tex:95–127,223–241,1121–1133`. -/

noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom
open Hilbert16.CleanRoom.JointGrowth Hilbert16.PacketCalculus

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model D} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension D} {V : Set (Space k)} {X : ChartDispersal A word array E}
  {Q : ChartFramePacket A word E' V}

/-- A tree with children read from a common exponent set is pruned at zero prefixes. -/
theorem zeroPrefixPruned_of_supportPacketTree
    {T : Type} (core : PacketCore T F n b) {shifts : Set (Retest.FlagExponent m)}
    (finite : Retest.PrefixLeftFinite shifts)
    (tree : core.tree = supportPacketTree array shifts finite) : ZeroPrefixPruned core := by
  intro sign j c child i
  rw [tree] at child ⊢
  obtain ⟨ν, support, zeroPrefix, _⟩ := child
  exact ⟨ν, support, funext fun l => congrFun zeroPrefix ⟨l.val, lt_trans l.isLt i.isLt⟩,
    congrFun zeroPrefix i⟩

end Hilbert16.RawPackets
