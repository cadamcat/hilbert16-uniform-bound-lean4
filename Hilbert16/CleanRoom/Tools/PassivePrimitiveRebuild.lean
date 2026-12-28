import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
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
import Hilbert16.CleanRoom.MatchedRoomsRecut
import Hilbert16.CleanRoom.PrimitiveProjection
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.PassivePrimitiveProjection
import Hilbert16.CleanRoom.Tools.PassivePrimitiveRecut
import Hilbert16.CleanRoom.Tools.PassiveTerminalExtraction
import Hilbert16.CleanRoom.Tools.PassiveZero
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Rebuild a primitive occurrence on the passive chart

The original and refined occurrences carry the same primitive table. The
refined occurrence carries its own chart packet and cut. Its matched rooms use the
refined datum and identity transitions on inserted bands, and signed terminal
descent is read from the passive projection.
Source: `04-calculus.tex:95–122,1107–1137`, `11-counting.tex:881–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.OneRateLayers
open Refinement

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {input : PrimitiveFlagMap model C}
  {replay : PrimitiveFlagMap model D} {word : List (Fin a)}
  {E : FlagChartExtension D} {V : Set (Space S.freeCount)}
  {old : PacketCore (FlagLift F) F n b}

/-- A carried leaf reads its ambient derivative at the unchanged independent input of its cut. -/
theorem PrimitiveOccurrence.Realizes.value {w : PrimitiveOccurrence model input word} (h : w.Realizes old)
    (x : Space (n + k)) (hx : x ∈ old.realDomain) :
    old.realFunction x = ((RootExpression.primitive model input word).eval x : ℂ) := by
  have core : old = recut w.packet.core w.cutOrdinary w.cutFree w.inside := eq_of_heq h.2.2.2.1
  rw [core] at hx ⊢
  have onChart : x ∈ w.packet.core.realDomain := w.inside.2.2.2 hx
  exact (w.packet.core.realFunction_identity x onChart).symm.trans (w.packet.actual_jet x onChart)

/-- The actual refined datum supplies its uniform forward bounds and its selected identity transitions.
Source: `04-calculus.tex:95–122,1107–1117,1133–1136`. -/
def SelectedPrimitiveMatchedReads (node : Fin m ↪o Fin S.scaleCount)
    (Q : ChartFramePacket replay word E V) : Prop :=
  UniformDatumOn Q.data ∧ RetestSelection node Q.data.regime Q.data

/-- All other primitive rebuild fields follow from the common chart,
the signed extraction, and the paid room comparisons. -/
theorem rebuild_primitive_of_matched_reads
    (joint : JointGrowth.ListedJoint)
    (Q : ChartFramePacket replay word E V)
    (record : JointGrowth.Recorded Q.core (fun _ : Fin 1 => Q.core))
    (w : PrimitiveOccurrence model input word) (oldReal : w.Realizes old)
    (erase : Fin (m+1) → FlagLift S.signature → FlagLift F)
    (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (arguments : replay.arguments = input.arguments ∘ project S free)
    (array : Q.core.tree.array =
      w.table S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit D replay word)
    (reads : SelectedPrimitiveMatchedReads S.oldNode Q) :
    rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free) erase
      (.primitive model input word) old w Q.core
      ⟨.primitive model replay word, PrimitiveOccurrence.full w.table Q⟩ := by
  let law : UniformDatumLaw Q.core := ⟨Q.data,reads.1⟩
  have newReal : (PrimitiveOccurrence.full w.table Q).Realizes Q.core :=
    PrimitiveOccurrence.full_realizes oldReal.1 array reads.1.2.2.2.2
  have possible := PrimitiveProjection.possible_of_passive_zero Q eligible maps scales sub strict
    references arguments law (PrimitiveProjection.passiveZero_isSome joint D law record Q.reference_covered)
  have frame : RootFrame D Q.core :=
    ⟨rfl,E,Q.regular,heq_of_eq Q.logarithm_frame,heq_of_eq Q.backgroundAtlas_frame,
      fun x _ => heq_of_eq (congrFun Q.realLift_frame x)⟩
  refine ⟨oldReal,replay,law,PrimitiveOccurrence.full w.table Q,rfl,rfl,frame,Q.chart_domain,?_,newReal,possible,
    ⟨rfl,Q.data.regime,Q.data,reads.1,reads.2⟩⟩
  exact ⟨fun x hx => maps (Q.chart_domain hx),fun x _ => congrFun arguments x⟩

/-- A restriction of the replayed chart packet holds a tail of its chart's reference sequence. -/
private theorem references_of_restriction (Q : ChartFramePacket replay word E V)
    {Z : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit}
    (cut : PacketRestriction Q.core Z) : ∀ᶠ q in atTop, D.reference q ∈ Z.realDomain := by
  obtain ⟨N, covered⟩ := eventually_atTop.mp Q.reference_covered
  have onChart (q : ℕ) : D.reference (q + N) ∈ Q.core.realDomain :=
    covered _ (Nat.le_add_left _ _)
  let anchors : PacketRegimeWitness Q.core :=
    { point := fun q => D.reference (q + N)
      admissible := onChart
      ordinary_converges := D.ordinary_limit.comp (tendsto_add_atTop_nat N)
      flag := D.flag.tail N
      flag_saturated := D.flag_saturated.tail N
      flag_scale := fun q i => (congrFun (D.reference_scale (q + N)) i).trans
        (Q.scale_identity _ (onChart q) i).symm
      flag_background := fun q i => (congrFun (D.reference_background (q + N)) i).trans
        (congrArg Complex.re (Q.background_identity _ (onChart q) i)).symm }
  obtain ⟨j, hj⟩ := eventually_atTop.mp (packetRestriction_eventually_mem_regime cut anchors
    (PacketRequest.nonempty S.scaleCount S.ordinaryCount S.freeCount S.flag.ordinaryLimit).some)
  refine eventually_atTop.mpr ⟨j + N, fun q hq => ?_⟩
  have inside := hj (q - N) (by omega)
  change D.reference (q - N + N) ∈ Z.realDomain at inside
  rwa [Nat.sub_add_cancel (by omega : N ≤ q)] at inside

/-- A replayed primitive may be cut to the domains of its occurrence on the refined frame. The cut preserves the
matched reads of the original chart packet and gives a recorded one-member list. The passive diagram on that list
proves the terminal coefficient comparison of the operands. See `03-separation.tex:92–94` and
`04-calculus.tex:1091–1137`. -/
theorem rebuild_primitive_recut_of_matched_reads
    (joint : JointGrowth.ListedJoint) (Q : ChartFramePacket replay word E V)
    (record : JointGrowth.Recorded Q.core (fun _ : Fin 1 => Q.core))
    (w : PrimitiveOccurrence model input word) (oldReal : w.Realizes old)
    (erase : Fin (m+1) → FlagLift S.signature → FlagLift F)
    (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (arguments : replay.arguments = input.arguments ∘ project S free)
    (array : Q.core.tree.array =
      w.table S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit D replay word)
    (reads : SelectedPrimitiveMatchedReads S.oldNode Q)
    {O : Set (Space S.ordinaryCount)} {W : Set (Space S.freeCount)} (inside : Inside Q.core O W)
    (tails : PrimitiveTable.CutFreeTails Q.core W) :
    let Z := recut Q.core O W inside
    let w' : PrimitiveOccurrence model replay word := ⟨w.table, E, V, Q, O, W, inside⟩
    rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free) erase
      (.primitive model input word) old w Z ⟨.primitive model replay word, w'⟩ ∧
    Terminal S old.toPacketAtlas Z.toPacketAtlas ∧
    JointGrowth.Recorded Z (fun _ : Fin 1 => Z) := by
  intro Z w'
  have cut : PacketRestriction Q.core Z := PrimitiveTable.CutFreeTails.restriction inside tails
  have covered := references_of_restriction Q cut
  have matched : MatchedRooms S.oldNode Q.data.regime :=
    ⟨Q.data, reads.1, reads.2⟩
  obtain ⟨anchors, selected⟩ := matched.recut_of_restriction inside cut
  have record' : JointGrowth.Recorded Z (fun _ : Fin 1 => Z) :=
    record.recut_all inside (fun _ => inside) ⟨_, (anchors.admissible 0).2⟩ anchors
  have law : UniformDatumLaw Z := selected.uniform
  have domain : Z.realDomain ⊆ D.domain := cut.real_subset.trans Q.chart_domain
  have possible := PrimitiveProjection.possible_of_passive_zero_on domain covered eligible maps scales sub strict
    references arguments law (PrimitiveProjection.passiveZero_isSome joint D law record' covered)
  have newReal : w'.Realizes Z := ⟨oldReal.1, array, tails, HEq.rfl, reads.1.2.2.2.2⟩
  have frame : RootFrame D Q.core :=
    ⟨rfl, E, Q.regular, heq_of_eq Q.logarithm_frame, heq_of_eq Q.backgroundAtlas_frame,
      fun x _ => heq_of_eq (congrFun Q.realLift_frame x)⟩
  exact ⟨⟨oldReal, replay, law, w', rfl, rfl, frame.of_restriction cut, domain,
    ⟨fun _ hx => maps (domain hx), fun x _ => congrFun arguments x⟩, newReal, possible,
    rfl, anchors, selected⟩, PrimitiveProjection.terminal_of_possible law oldReal.realized newReal.realized possible,
    record'⟩

#print axioms PrimitiveOccurrence.Realizes.value
#print axioms rebuild_primitive_of_matched_reads
#print axioms rebuild_primitive_recut_of_matched_reads

end Hilbert16.CleanRoom.Joint
