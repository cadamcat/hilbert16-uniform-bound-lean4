import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.Calculus.InitialChartTraceList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptMember
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnAppend
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ConcreteRawRetagging
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredLibrary
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredOriginalBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredPreparedStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OriginalSweptBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayBounds
/-! # One list on the selected original primitive chart

The finite original calls have one ordinary and free room. Their
actual raw cores join the constant chart on that room with their
native column windows. Source: `04-calculus.tex:95–127,223–241`,
`11-counting.tex:838–879`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.RawPackets Hilbert16.RawPacketCovers Hilbert16.LocalElimination
open Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData JointGrowth

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : TerminalAtomicPresentation T} {H : AtomicFrameChart A}
  {E : FlagChartExtension H.coordinates} {V : Set (Space H.freeCount)}
  (hm : 0 < H.scaleCount) (opened : IsOpen V) (within : V ⊆ H.coordinates.freeDomain)

local notation "L" => initialChartCore H.coordinates hm E V opened within

/-- An original call appends its literal packet on the common chart,
including its own windows when the pulse is weighted. -/
theorem measuredListed_appendOriginalCall {v : ℕ} {W : Fin v → FrameAtom L}
    (law : MeasuredLibrary L W) (Q : AtomicCallConcretePlanSource H E V) :
    MeasuredLibrary L (Fin.snoc W (initialChartAtom hm opened within Q.packet)) := by
  have bounds := Q.origin.sweptBounds.2
  have lift : Function.Injective Q.packet.core.primitiveLift := by
    rw [Q.trace.core]
    exact fun _ _ h => h
  have pruned : ZeroPrefixPruned Q.packet.core := by
    rw [Q.trace.core]
    exact bounds.pruned
  obtain ⟨chart, near, order, measured⟩ := law
  exact ⟨chart, near, order, measuredSweptList_initialChart_append hm opened within measured Q.packet
    (Q.origin.measuredReplayBounds Q.trace chart (initialChartAtom hm opened within Q.packet) rfl)
    (Q.trace.raw_representative_copies Q.origin) lift pruned⟩

/-- Every originally selected primitive core remains at its selected
index after all the original calls have joined the chart. -/
theorem measuredListed_originalCalls {r : ℕ} (Q : Fin r → AtomicCallConcretePlanSource H E V)
    (regular : FlagChartRegular E)
    (tail : ∀ᶠ q in atTop, (fun j => H.coordinates.reference q (Fin.natAdd H.ordinaryCount j)) ∈ V) :
    ∃ (W : Fin (1 + r) → FrameAtom L) (slot : Fin r → Fin (1 + r)),
      MeasuredLibrary L W ∧ (∀ i, (W i).core.realDomain = (L).realDomain) ∧
        ∀ i, (W (slot i)).core = (Q i).packet.core := by
  have initial : MeasuredLibrary L (fun _ : Fin 1 => FrameAtom.context L) := by
    obtain ⟨_, regime, _⟩ := initialChartTrace_regime hm opened within tail
    have frame : RootFrame H.coordinates L := ⟨rfl, E, regular, HEq.rfl, HEq.rfl, fun _ _ => HEq.rfl⟩
    obtain ⟨chart, near, measured⟩ := measuredSweptList_initialChart frame regime
    exact ⟨chart, near, 0, measured⟩
  induction r with
  | zero =>
    exact ⟨fun _ => FrameAtom.context L, Fin.elim0, initial,
      fun _ => rfl, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨W, slot, law, rooms, retained⟩ := ih (fun i => Q i.castSucc)
    let Z := initialChartAtom hm opened within (Q (Fin.last r)).packet
    refine ⟨Fin.snoc W Z, Fin.snoc (fun i => (slot i).castSucc) (Fin.last (1 + r)),
      measuredListed_appendOriginalCall hm opened within law (Q (Fin.last r)), ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact initialChartAtom_realDomain hm opened within _
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact rooms i
    · intro i
      induction i using Fin.lastCases with
      | last =>
        have lastMember : Fin.snoc (α := fun _ => FrameAtom L) W Z (Fin.last (1 + r)) = Z :=
          Fin.snoc_last _ _
        rw [Fin.snoc_last, lastMember]
        rfl
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact retained i

#print axioms measuredListed_appendOriginalCall
#print axioms measuredListed_originalCalls

end Hilbert16.CleanRoom.Refinement
