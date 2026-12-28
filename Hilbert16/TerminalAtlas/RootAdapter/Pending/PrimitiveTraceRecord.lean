import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.InitialChartTraceList
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.ShrinkChartBounds
import Hilbert16.CleanRoom.Calculus.ShrinkChartPlans
import Hilbert16.CleanRoom.Calculus.TraceChartCopies
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ConcreteRawRetagging
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # The recorded list of a primitive trace

The finite plans and column estimates of a chart dispersal are read on
its exact restricted trace. The constant chart and that member have the
same real domain, so the recorded list may be based at the member.
Source: `04-calculus.tex:95–127,223–241,1121–1133`. -/

set_option autoImplicit false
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

/-- The selected trace gives a recorded one-member list on its literal core
when its plan has chart bounds on every ready column. -/
theorem ChartFrameCohortPlanTrace.recorded_on_initialChart
    (trace : ChartFrameCohortPlanTrace X Q) (origin : ConcreteChartDispersalOrigin X)
    (joint : ListedJoint) (leaf : DispersalLeaf X) (pruned : ZeroPrefixPruned X.core) :
    Recorded Q.core (fun _ : Fin 1 => Q.core) := by
  have opened : IsOpen V := trace.free ▸ trace.shrink.free_open
  have within : V ⊆ D.freeDomain := trace.free ▸ trace.shrink.jet.freeDomain_inside
  have tail := trace.shrink.free_reference
  rw [trace.free] at tail
  have lift : Function.Injective Q.core.primitiveLift := by
    rw [trace.core]
    exact fun _ _ h => h
  have prune : ZeroPrefixPruned Q.core := by
    rw [trace.core]
    exact pruned
  have plans := JointGrowth.ChartFrameCohortPlanTrace.chartPlans trace leaf.plans
  have bounds := JointGrowth.ChartFrameCohortPlanTrace.plannedChartBounds trace leaf.bounds
  obtain ⟨_, anchors, _⟩ := initialChartTrace_regime (E := E') X.nodes_pos opened within tail
  let Z := initialChartAtom X.nodes_pos opened within Q
  let K := Hilbert16.TerminalAtlas.initialChartCore D X.nodes_pos E' V opened within
  let T : Fin 2 → FrameAtom K := Fin.snoc (α := fun _ => FrameAtom K) (fun _ : Fin 1 => FrameAtom.context K) Z
  let i₀ : Fin 2 := Fin.last 1
  have list : ListedLaw K T :=
    listed_initialChart_primitive X.nodes_pos opened within Q plans bounds anchors
      (trace.raw_representative_copies origin) lift prune
  have selected : T i₀ = Z := Fin.snoc_last _ _
  have same := initialChartAtom_realDomain X.nodes_pos opened within Q
  have room (i : Fin 2) : (T i).core.realDomain = K.realDomain := by
    induction i using Fin.lastCases with
    | last => rw [show Fin.last 1 = i₀ from rfl, selected, same]
    | cast i => simp only [T, Fin.snoc_castSucc] <;> rfl
  have regime : PacketRegimeWitness (T i₀).core := selected.symm ▸ Q.data.regime
  simpa only [selected, Z, initialChartAtom] using
    list.recordedMember joint i₀ regime (fun i => (room i).trans (room i₀).symm)

#print axioms zeroPrefixPruned_of_supportPacketTree
#print axioms ChartFrameCohortPlanTrace.recorded_on_initialChart

end Hilbert16.RawPackets
