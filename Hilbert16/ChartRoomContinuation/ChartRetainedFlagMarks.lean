import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.ChartFlagSampleGerms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.DeterminationSampleValues
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.PathRetagging
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.Pending.FlagLogFree
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Flag evaluations at retained marks after ordinary interpolation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open private freeLog_at_sample from Hilbert16.ChartRoomContinuation.ChartFlagSampleGerms

variable {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)} {R S : PacketRequest m n k b}
  {old : PacketTest F n b R} {next : PacketTest F n b S}

private theorem flagFreeMark_congr {x y : ComplexSpace (n + k)}
    (same : ∀ l : Fin k, x (Fin.natAdd n l) = y (Fin.natAdd n l)) (mark : FlagLift F) :
    (x ∈ flagFreeLogDomain mark ↔ y ∈ flagFreeLogDomain mark) ∧
      flagFreeLog mark x = flagFreeLog mark y := by
  cases mark with
  | none => exact ⟨by simp only [flagFreeLogDomain, Set.mem_ofPred_eq, same],
      funext (fun l => congrArg Complex.log (same l))⟩
  | some path =>
      have slow : pathSlowCoordinate path x = pathSlowCoordinate path y := by
        unfold pathSlowCoordinate
        rw [same]
      exact ⟨by simp only [flagFreeLogDomain, Set.mem_ofPred_eq, same, slow],
        by simp only [flagFreeLog, same, slow]⟩

/-- Each new band can read the original mark on its free inputs and
recover its own free logarithms there.
Source: `03-separation.tex:106–112`, `04-calculus.tex:141–158,223–241,795–817`. -/
def RetainedChartFreeMarks (P : ChartFramePacket A word E V)
    (Ev : PacketEvaluation P.core old) (next : PacketTest F n b S) : Prop :=
  ∀ sign j z, z ∈ (next.geometry.room sign j).domain →
    next.input z ∈ flagFreeLogDomain (Ev.lift sign j) ∧
      flagFreeLog (Ev.lift sign j) (next.input z) = next.path.freeLog z

/-- Keeping the free input and sitting inside the old band's room suffices
for its original mark to remain defined on the new band.
Source: `04-calculus.tex:141–158,223–241,795–817`. -/
theorem retainedChartFreeMarks_of_room_subset (P : ChartFramePacket A word E V)
    (Ev : PacketEvaluation P.core old) (free : next.path.freeLog = old.path.freeLog)
    (subset : ∀ sign j, (next.geometry.room sign j).domain ⊆ (old.geometry.room sign j).domain) :
    RetainedChartFreeMarks P Ev next := by
  intro sign j z hz
  have inside := subset sign j hz
  have domain := chartFramePacket_logDomain_of_evaluation P Ev sign j inside
  have same (l : Fin k) : old.input z (Fin.natAdd n l) = next.input z (Fin.natAdd n l) := by
    simp only [PacketTest.input, Fin.append_right, free]
  obtain ⟨domainEq, values⟩ := flagFreeMark_congr same (Ev.lift sign j)
  refine ⟨domainEq.mp domain.1, ?_⟩
  rw [← values, free]
  funext l
  exact (flagLogVector_free F _ _ l).symm.trans
    (freeLog_at_sample P.logarithm_frame Ev sign j inside l)

/-- On tests carrying the old free marks, evaluate the chart's logarithms and
backgrounds at those marks with the new ordinary input.
Source: `04-calculus.tex:90–158,223–241,795–817`. -/
theorem chartFrame_flagEvaluation_of_retained_marks (P : ChartFramePacket A word E V)
    (Ev : PacketEvaluation P.core old)
    (marks : RetainedChartFreeMarks P Ev next) (rooms : ChartTestRooms E next)
    (range : ∀ sign j, (next.geometry.room sign j).domain ⊆ chartFramePreimage next E.domain) :
    ∃ V' : PacketFlagEvaluation P.core next, V'.lift = Ev.lift := by
  let t := next
  have ord (z : ℂ) : complexOrdinaryPart (t.input z) = t.ordinary.value z :=
    complexOrdinaryPart_chartInput t.path t.ordinary.value z
  have bg (sign : Bool) (j l : Fin m) : P.core.background sign j l =
      flagFrameBackgroundRaw E P.regular l ⟨j.castSucc, 0⟩ := by
    rw [P.core.background_raw_identity, P.backgroundAtlas_frame]
    rfl
  have logDomain (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (t.geometry.room sign j).domain) :
      t.input z ∈ flagLogDomain E (Ev.lift sign j) := by
    refine ⟨(marks sign j z hz).1, ?_⟩
    change complexOrdinaryPart (t.input z) ∈ E.domain
    rw [ord]
    exact (range sign j hz).2
  have bgValue (sign : Bool) (j l : Fin m) (z : ℂ) (hz : z ∈ (t.geometry.room sign j).domain) :
      ∀ r : RepresentativeAt (P.core.background sign j l) (Ev.lift sign j) (t.input z),
        r.value = (t.geometry.determination sign j).background z l := by
    rw [bg]
    intro r
    change (if (0 : Space j.castSucc.val) = 0 then E.background (complexOrdinaryPart (t.input z)) l
      else 0) = _
    rw [ite_eq_left rfl, ord]
    exact (rooms.1 sign j z hz l).symm
  have logValue (sign : Bool) (j l : Fin m) (z : ℂ) (hz : z ∈ (t.geometry.room sign j).domain) :
      ∀ r : RepresentativeAt (P.core.logarithm sign j l) (Ev.lift sign j) (t.input z),
        r.value = (t.geometry.determination sign j).logarithm l z := by
    rw [P.logarithm_frame]
    intro r
    have tag : r.representative = Ev.lift sign j := r.same_lift
    change flagLogarithms E r.representative (t.input z) l = _
    rw [tag]
    change flagLogVector F (E.background (complexOrdinaryPart (t.input z)))
      (flagFreeLog (Ev.lift sign j) (t.input z)) l = _
    rw [ord, (marks sign j z hz).2]
    let D := chartDetermination E t.path t.ordinary.value t.ordinary.domain
      t.ordinary.domain_open t.ordinary.holomorphic
    have chartDom : z ∈ D.domain :=
      ⟨t.geometry.path_domain sign j hz, (range sign j hz).1, (range sign j hz).2⟩
    exact (sameFreeLog_determination_values_at t.path t.path rfl D
      (t.geometry.determination sign j) z chartDom (t.geometry.domain_inside sign j hz)
      (funext (rooms.1 sign j z hz)) l).symm
  let B := fun sign j l => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    (P.core.background sign j l) (t.geometry.room sign j).domain t.input (Ev.lift sign j)
    (fun z _ => by
      rw [bg]
      exact ⟨univ, Ev.lift sign j, isOpen_univ, mem_univ _, rfl, fun w hw => by
        change complexOrdinaryPart (t.input w) ∈ E.domain
        rw [ord]
        exact (range sign j hw.2).2⟩)
  let L := fun sign j l => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    (P.core.logarithm sign j l) (t.geometry.room sign j).domain t.input (Ev.lift sign j)
    (fun z _ => by
      rw [P.logarithm_frame]
      exact ⟨univ, Ev.lift sign j, isOpen_univ, mem_univ _, rfl, fun w hw => logDomain sign j w hw.2⟩)
  refine ⟨{
    lift := Ev.lift
    root_lifts := Ev.root_lifts
    background := B
    logarithm := L
    background_lift := fun _ _ _ => rfl
    logarithm_lift := fun _ _ _ => rfl
    cutoffDomain := fun _ => ∅
    cutoff := fun c =>
      Hilbert16.PacketCalculus.evaluationOfLocalCoverage (P.core.cutoff c) ∅ t.input
        (Ev.cutoff c).lift (fun _ hz => hz.elim)
    background_identity := ?_
    logarithm_identity := ?_ }, rfl⟩
  · intro sign j l z hz
    obtain ⟨r, hr⟩ := (B sign j l).sample_representative hz
    exact (hr []).trans (bgValue sign j l z hz r)
  · intro sign j l z hz
    obtain ⟨r, hr⟩ := (L sign j l).sample_representative hz
    exact (hr []).trans (logValue sign j l z hz r)

#print axioms retainedChartFreeMarks_of_room_subset
#print axioms chartFrame_flagEvaluation_of_retained_marks

end Hilbert16.FramePolynomial.ChartRoomAssembly
