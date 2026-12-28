import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Sequences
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
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.InitialChartTraceList
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.ShrinkChartBounds
import Hilbert16.CleanRoom.Calculus.ShrinkChartPlans
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.PassivePrimitiveRebuild
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ConcreteRawRetagging
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveTraceRecord
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeList
import Hilbert16.TerminalAtlas.RootAdapter.Pending.TracedLeafRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
/-! # Append a retested primitive on the common chart

A trace whose planned bounds have safe ready columns can be appended to
the initial chart list. The retest reads the same primitive core as the
list, with the old coefficient table and the retained projected inputs.
Source: `04-calculus.tex:95–127,223–241,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.RawPackets
open Hilbert16.TerminalAtlas Hilbert16.PacketCalculus Joint JointGrowth

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {input : PrimitiveFlagMap model C} {replay : PrimitiveFlagMap model D} {word : List (Fin a)}
  {E E₀ : FlagChartExtension D} {V : Set (Space S.freeCount)}
  {old : PacketCore (FlagLift F) F n b} {array : PairedArray S.scaleCount S.ordinaryCount S.flag.ordinaryLimit}
  {X : ChartDispersal replay word array E₀}

/-- A selected trace with its native all-ready bounds supplies the
primitive branch of the finite recipe extension. -/
theorem extendsWith_retestedPrimitive
    (hm : 0 < S.scaleCount) (opened : IsOpen V) (within : V ⊆ D.freeDomain)
    {Q : ChartFramePacket replay word E V} (trace : ChartFrameCohortPlanTrace X Q)
    (origin : ConcreteChartDispersalOrigin X) (leaf : DispersalLeaf X)
    (pruned : ZeroPrefixPruned X.core) (joint : ListedJoint)
    (w : PrimitiveOccurrence model input word) (oldReal : w.Realizes old)
    (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain C.domain)
    (oldRoom : MapsTo (project S free)
      (initialChartCore D hm E V opened within).realDomain old.realDomain)
    (scales : ∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (arguments : replay.arguments = input.arguments ∘ project S free)
    (tableArray : Q.core.tree.array =
      w.table S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit D replay word)
    (seams : ∀ (R : PacketRequest S.scaleCount S.ordinaryCount S.freeCount S.flag.ordinaryLimit)
      {T : PacketTest S.signature S.ordinaryCount S.flag.ordinaryLimit (X.plan R).working}
      (Ev : PacketEvaluation X.core T), Unused S.oldNode Ev)
    {ρ : ℝ} (raw : RawUnused S.oldNode X.core.coefficientFamily
      (Metric.ball (complexify S.flag.ordinaryLimit) ρ)) :
    let L := initialChartCore D hm E V opened within
    ExtendsWith (L := L) (RetestedMember (D := D) free L (Metric.ball (complexify S.flag.ordinaryLimit) ρ)
      (.primitive model input word) old w) := by
  intro L v T list room
  let Z := initialChartAtom hm opened within Q
  let T' := Fin.snoc (α := fun _ => FrameAtom L) T Z
  have Zroom : Z.core.realDomain = L.realDomain := initialChartAtom_realDomain hm opened within Q
  have lift : Function.Injective Q.core.primitiveLift := by
    rw [trace.core]
    exact fun _ _ h => h
  have prune : ZeroPrefixPruned Q.core := by rw [trace.core]; exact pruned
  have appended : ListedLaw L T' :=
    listed_initialChart_append hm opened within list Q (JointGrowth.ChartFrameCohortPlanTrace.chartPlans trace leaf.plans)
      (JointGrowth.ChartFrameCohortPlanTrace.plannedChartBounds trace leaf.bounds) (trace.raw_representative_copies origin) lift prune
  have sameRoom (j : Fin (v + 1)) : (T' j).core.realDomain = L.realDomain := by
    induction j using Fin.lastCases with
    | last => rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]; exact Zroom
    | cast j => simpa only [T', Fin.snoc_castSucc] using room j
  have record := trace.recorded_on_initialChart origin joint leaf pruned
  obtain ⟨U, _, rebuilt, terminal, realizes, unused⟩ :=
    primitiveLeafRetest_of_selected_trace trace origin joint record w oldReal eligible maps scales sub strict
      references arguments tableArray seams raw
  let result : Presented (FlagLift S.signature) D :=
    ⟨.primitive model replay word, PrimitiveOccurrence.full w.table U⟩
  refine ⟨v + 1, T', Fin.last v, CanonicalList.Extends.snoc T Z, appended, sameRoom, ?_⟩
  rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]
  refine ⟨result, rebuilt, realizes, terminal, unused, realizes.value, ?_, Zroom⟩
  intro x hx
  change Q.core.realFunction x = old.realFunction (project S free x)
  rw [realizes.value x hx, oldReal.value (project S free x) (oldRoom (Zroom ▸ hx))]
  change (independentJet word kernel.transfer (replay.arguments x) : ℂ) =
    (independentJet word kernel.transfer (input.arguments (project S free x)) : ℂ)
  rw [arguments, Function.comp_apply]

#print axioms extendsWith_retestedPrimitive

end Hilbert16.CleanRoom.Refinement
