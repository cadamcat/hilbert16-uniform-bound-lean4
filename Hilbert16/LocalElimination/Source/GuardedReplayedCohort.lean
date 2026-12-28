import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.BaseFrameLibrary
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.RoomRetention
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.PassiveFixedCohort
import Hilbert16.LocalElimination.Source.ReplayedFrameLibrary
import Hilbert16.LocalElimination.Source.ReplayedNativePreparation
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalFixedRooms
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.ConcreteFramePlanWords
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.PreparationFits
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
/-! # The guarded native library on the selected common replay room

The fixed dispersal traces determine the joint carrier and the literal
native preparation. Each member retains its actual packet on the same
ordinary and free rooms, including the unit free slice.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–127,1107–1137`, `11-counting.tex:864–894`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.OneRateLayers
open Hilbert16.FramePolynomial Hilbert16.RawPackets.AtomicResidualPacketData

/-- The selected common room gives the literal joint native library with
all three preparation guards and the actual member packets. -/
theorem exists_guardedReplayedCohort
    {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E₀ : FlagChartExtension D}
    {I : Type} [Fintype I]
    {arity : I → ℕ} {kernel : ∀ i, ScalarKernel (arity i)}
    {model : ∀ i, PrimitiveCertificate (kernel i)}
    {input : ∀ i, PrimitiveFlagMap (model i) D} {word : ∀ i, List (Fin (arity i))}
    {array : I → PairedArray m n b} {free : Fin r ↪o Fin k}
    (cohort : PassiveFixedChartCohort free E₀ input word array) (base : I) :
    ∃ (E : FlagChartExtension D) (V : Set (Space k))
      (Q : ∀ i, ChartFramePacket (input i) (word i) E V)
      (R : ChartFramePacket (input base) (word base) E V)
      (Y : I → FrameAtom R.core)
      (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (refines : ∀ K : PacketRequest m n k b, K.Refines (prepare K)),
      (∀ i, (Q i).core.tree.array = array i) ∧ (∀ i, (Y i).core = (Q i).core) ∧
      PrimitiveRooms.slice D free (fun _ => 1) V ∧
      (∀ h : R.data.availability.History,
        ∃ K : PacketRequest m n k b, (R.data.availability.state h).request = (R.data.plan K).working) ∧
      PreparationDomainPullbacks R.core prepare ∧ GuardedPreparationFits R.core prepare ∧
      NativeFiniteRooms.KeepsRooms R.core prepare ∧ PreparationReadsWords prepare ∧
      BaseFrameLibrary R.data
        (fun o : Option I => chartFrameSource E R.regular (Option.elim o (FrameAtom.context R.core) Y))
        prepare refines := by
  obtain ⟨E,V,_,_,_,_,_,sliced,members⟩ := cohort
  choose Ei X Q origin arrayEq trace fixedRoom using members
  choose O fixed inside using fixedRoom
  let traceData := fun i => (trace i).some
  obtain ⟨R,Y,joint,member,own,plan,rooms,_,_,_,states,M,l,prepare,refines,
    ctxData,memberData,literal,prepares,library⟩ :=
    exists_replayedCohortFrameLibrary Q traceData base
  obtain ⟨domains,fits,keeps⟩ := replayedNativePreparation_controls Q origin traceData base O fixed inside R
    joint plan rooms own Y member M ctxData memberData l prepare literal prepares
  have exactWords :=
    Hilbert16.RawPackets.replayedLiteralFramePreparation_derivatives Q origin traceData base R
      joint plan Y member M ctxData memberData l prepare literal
  have words : PreparationReadsWords prepare := by
    intro K K' subset
    rw [exactWords K, exactWords K']
    exact subset
  exact ⟨E,V,Q,R,Y,prepare,refines,arrayEq,member,sliced,states,domains,fits,keeps,words,library⟩

#print axioms exists_guardedReplayedCohort

end Hilbert16.CleanRoom
