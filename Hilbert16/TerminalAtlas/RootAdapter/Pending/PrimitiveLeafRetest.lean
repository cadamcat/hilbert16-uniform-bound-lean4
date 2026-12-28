import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.PassivePrimitiveRebuild
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
/-! # The retest of a carried primitive occurrence

A primitive retest keeps its coefficient table and the actual packet on
the refined chart. The passive projection compares the terminal arrays
on the occurrence cores. The raw identities are on the same refined core.
Source: `04-calculus.tex:95–122,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.PacketCalculus
open Refinement JointGrowth

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {input : PrimitiveFlagMap model C} {replay : PrimitiveFlagMap model D} {word : List (Fin a)}
  {E : FlagChartExtension D} {V : Set (Space S.freeCount)}
  {old : PacketCore (FlagLift F) F n b}

/-- A selected chart packet and its raw identities give the four retest fields
of the carried occurrence on its full rooms. -/
theorem primitiveLeafRetest_of_chart_packet
    (joint : ListedJoint) (Q : ChartFramePacket replay word E V)
    (record : Recorded Q.core (fun _ : Fin 1 => Q.core))
    (w : PrimitiveOccurrence model input word) (oldReal : w.Realizes old)
    (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (arguments : replay.arguments = input.arguments ∘ project S free)
    (array : Q.core.tree.array =
      w.table S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit D replay word)
    (reads : SelectedPrimitiveMatchedReads S.oldNode Q)
    {ρ : ℝ} (raw : RawUnused S.oldNode Q.core.coefficientFamily
      (Metric.ball (complexify S.flag.ordinaryLimit) ρ)) :
    let w' := PrimitiveOccurrence.full w.table Q
    rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free) (fun _ _ => none)
      (.primitive model input word) old w Q.core ⟨.primitive model replay word, w'⟩ ∧
    Terminal S old.toPacketAtlas Q.core.toPacketAtlas ∧ w'.Realizes Q.core ∧
    RawUnused S.oldNode Q.core.coefficientFamily (Metric.ball (complexify S.flag.ordinaryLimit) ρ) := by
  obtain ⟨rebuilt, terminal, _⟩ :=
    rebuild_primitive_recut_of_matched_reads joint Q record w oldReal (fun _ _ => none)
      eligible maps scales sub strict references arguments array reads
      (inside_self Q.core) (PrimitiveTable.cutFreeTails_self Q.core)
  have realized := PrimitiveOccurrence.full_realizes (U := Q) oldReal.1 array reads.1.2.2.2.2
  exact ⟨by simpa only [recut_self, PrimitiveOccurrence.full] using rebuilt,
    by simpa only [recut_self] using terminal, realized, raw⟩

#print axioms primitiveLeafRetest_of_chart_packet

end Hilbert16.CleanRoom.Joint
