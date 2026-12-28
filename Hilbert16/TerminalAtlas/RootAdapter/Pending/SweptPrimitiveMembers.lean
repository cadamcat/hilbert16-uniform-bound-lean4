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
import Hilbert16.CleanRoom.Calculus.InitialChartTraceList
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnAppend
import Hilbert16.CleanRoom.Calculus.TraceChartCopies
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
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
import Hilbert16.TerminalAtlas.RootAdapter.Pending.InitialSweptTraceList
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredLibrary
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredOriginalBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveTraceRecord
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReadyPrimitiveMember
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeList
import Hilbert16.TerminalAtlas.RootAdapter.Pending.TracedLeafRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
/-! # Retested native occurrences in a common swept list

Every chosen occurrence retains its traced core, its old coefficient
table and its own good windows. A finite list of these members uses
the union of their sweeps on the common chart.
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
  {L : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit}

/-- Extend a swept list by a member with the specified retest property,
retaining the short windows of every earlier member. -/
def SweptExtension (L : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (property : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit → Prop) : Prop :=
  ∀ {v : ℕ} (T : Fin v → FrameAtom L), MeasuredLibrary L T →
    (∀ e, (T e).core.realDomain = L.realDomain) →
    ∃ (Z : FrameAtom L), MeasuredLibrary L (Fin.snoc (α := fun _ => FrameAtom L) T Z) ∧
      Z.core.realDomain = L.realDomain ∧ property Z.core

/-- Append the selected primitive with the exact native reply, then
use the recorded member itself to witness its retested occurrence. -/
theorem sweptExtension_retestedPrimitive
    (hm : 0 < S.scaleCount) (opened : IsOpen V) (within : V ⊆ D.freeDomain)
    {Q : ChartFramePacket replay word E V} (trace : ChartFrameCohortPlanTrace X Q)
    (origin : ConcreteChartDispersalOrigin X) (pruned : ZeroPrefixPruned X.core) (joint : ListedJoint)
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
      (Metric.ball (Hilbert16.Blueprint.complexify S.flag.ordinaryLimit) ρ)) :
    let L := initialChartCore D hm E V opened within
    SweptExtension L (RetestedMember (D := D) free L (Metric.ball (Hilbert16.Blueprint.complexify S.flag.ordinaryLimit) ρ)
      (.primitive model input word) old w) := by
  intro L v T list room
  let Z := initialChartAtom hm opened within Q
  let T' := Fin.snoc (α := fun _ => FrameAtom L) T Z
  have Zroom : Z.core.realDomain = L.realDomain := initialChartAtom_realDomain hm opened within Q
  have lift : Function.Injective Q.core.primitiveLift := by
    rw [trace.core]
    exact fun _ _ h => h
  have prune : ZeroPrefixPruned Q.core := by rw [trace.core]; exact pruned
  obtain ⟨chart, near, order, measured⟩ := list
  have appended : MeasuredLibrary L T' :=
    ⟨chart, near, order, measuredSweptList_initialChart_append hm opened within measured Q
      (origin.measuredReplayBounds trace chart Z rfl) (trace.raw_representative_copies origin) lift prune⟩
  have selected : T' (Fin.last v) = Z := Fin.snoc_last _ _
  have rooms (j : Fin (v + 1)) : (T' j).core.realDomain = L.realDomain := by
    induction j using Fin.lastCases with
    | last => rw [selected]; exact Zroom
    | cast j => simpa only [T', Fin.snoc_castSucc] using room j
  have regime : PacketRegimeWitness (T' (Fin.last v)).core := selected.symm ▸ Q.data.regime
  have record : JointGrowth.Recorded Q.core (fun _ : Fin 1 => Q.core) := by
    simpa only [selected, Z, initialChartAtom] using
      appended.listed.recordedMember joint (Fin.last v) regime (fun j => (rooms j).trans (rooms _).symm)
  obtain ⟨U, _, rebuilt, terminal, realizes, unused⟩ :=
    primitiveLeafRetest_of_selected_trace trace origin joint record w oldReal eligible maps scales sub strict
      references arguments tableArray seams raw
  let result : Presented (FlagLift S.signature) D :=
    ⟨.primitive model replay word, PrimitiveOccurrence.full w.table U⟩
  refine ⟨Z, appended, Zroom, ⟨result, rebuilt, realizes, terminal, unused, realizes.value, ?_, Zroom⟩⟩
  intro x hx
  change Q.core.realFunction x = old.realFunction (project S free x)
  rw [realizes.value x hx, oldReal.value (project S free x) (oldRoom (Zroom ▸ hx))]
  change (independentJet word kernel.transfer (replay.arguments x) : ℂ) =
    (independentJet word kernel.transfer (input.arguments (project S free x)) : ℂ)
  rw [arguments, Function.comp_apply]

/-- Keep each selected occurrence at its index during the finite
sequence of native appends. -/
theorem sweptExtension_family {u v : ℕ}
    (property : Fin u → PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit → Prop)
    (add : ∀ i, SweptExtension L (property i)) (T : Fin v → FrameAtom L)
    (law : MeasuredLibrary L T) (room : ∀ e, (T e).core.realDomain = L.realDomain) :
    ∃ (T' : Fin (v + u) → FrameAtom L) (out : Fin u → Fin (v + u)),
      MeasuredLibrary L T' ∧ (∀ e, (T' e).core.realDomain = L.realDomain) ∧
      ∀ i, property i (T' (out i)).core := by
  induction u with
  | zero => exact ⟨T, Fin.elim0, law, room, fun i => i.elim0⟩
  | succ u ih =>
    obtain ⟨T₁, out₁, law₁, room₁, selected₁⟩ := ih (fun i => property i.castSucc) (fun i => add i.castSucc)
    obtain ⟨Z, law₂, room₂, selected₂⟩ := add (Fin.last u) T₁ law₁ room₁
    refine ⟨Fin.snoc (α := fun _ => FrameAtom L) T₁ Z,
      Fin.snoc (α := fun _ => Fin (v + u + 1)) (fun i => (out₁ i).castSucc) (Fin.last (v + u)),
      law₂, fun i => ?_, fun i => ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using room₂
      | cast i => simpa only [Fin.snoc_castSucc] using room₁ i
    · induction i using Fin.lastCases with
      | last =>
        have lastOut : Fin.snoc (α := fun _ => Fin (v + u + 1)) (fun j => (out₁ j).castSucc)
            (Fin.last (v + u)) (Fin.last u) = Fin.last (v + u) := Fin.snoc_last _ _
        have lastMember : Fin.snoc (α := fun _ => FrameAtom L) T₁ Z (Fin.last (v + u)) = Z := Fin.snoc_last _ _
        rw [lastOut, lastMember]
        exact selected₂
      | cast i => simpa only [Fin.snoc_castSucc] using selected₁ i

#print axioms sweptExtension_retestedPrimitive
#print axioms sweptExtension_family

end Hilbert16.CleanRoom.Refinement
