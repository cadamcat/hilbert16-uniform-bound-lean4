import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.InterpolatedContinuedMarks
import Hilbert16.ChartRoomContinuation.InterpolatedMemberChartRange
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.DeterminationSampleValues
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Flag evaluations at a common continued chart mark -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)} {W : PacketRequest m n k b}

/-- On an interpolated chart test one continued mark gives the flag
evaluations on every room. In particular that mark also has a logarithm
representative at any sample contained in any of those rooms.
Source: `04-calculus.tex:90–122,141–158,223–241,745–817`. -/
theorem chartFrame_flagEvaluation_of_continuedMark (Q : ChartFramePacket A word E V)
    (t : PacketTest F n b W) (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path)
    (rooms : ChartTestRooms E t)
    (logs : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) :
    ∃ B : PacketFlagEvaluation Q.core t, ∀ sign j, B.lift sign j = some t.path := by
  let mark : FlagLift F := some t.path
  have ord (z : ℂ) : complexOrdinaryPart (t.input z) = t.ordinary.value z :=
    complexOrdinaryPart_chartInput t.path t.ordinary.value z
  have bg (sign : Bool) (j l : Fin m) : Q.core.background sign j l =
      flagFrameBackgroundRaw E Q.regular l ⟨j.castSucc, 0⟩ := by
    rw [Q.core.background_raw_identity, Q.backgroundAtlas_frame]
    rfl
  have localMark (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (t.geometry.room sign j).domain) :=
    I.continuedMark_on_room rules hz (logs sign j z hz)
  let background := fun sign j l => evaluationOfLocalCoverage
    (Q.core.background sign j l) (t.geometry.room sign j).domain t.input mark (fun z hz => by
      rw [bg]
      exact ⟨univ, mark, isOpen_univ, mem_univ _, rfl, fun w hw => (localMark sign j w hw.2).1.2⟩)
  let logarithm := fun sign j l => evaluationOfLocalCoverage
    (Q.core.logarithm sign j l) (t.geometry.room sign j).domain t.input mark (fun z hz => by
      rw [Q.logarithm_frame]
      exact ⟨univ, mark, isOpen_univ, mem_univ _, rfl, fun w hw => (localMark sign j w hw.2).1⟩)
  refine ⟨{
    lift := fun _ _ => mark
    root_lifts := rfl
    background := background
    logarithm := logarithm
    background_lift := fun _ _ _ => rfl
    logarithm_lift := fun _ _ _ => rfl
    cutoffDomain := fun _ => ∅
    cutoff := fun c =>
      evaluationOfLocalCoverage (Q.core.cutoff c) ∅ t.input mark (fun _ hz => hz.elim)
    background_identity := ?_
    logarithm_identity := ?_ }, fun _ _ => rfl⟩
  · intro sign j l z hz
    have value (r : RepresentativeAt (Q.core.background sign j l) mark (t.input z)) :
        r.value = (t.geometry.determination sign j).background z l := by
      revert r
      rw [bg]
      intro r
      change (if (0 : Space j.castSucc.val) = 0 then E.background (complexOrdinaryPart (t.input z)) l
        else 0) = _
      rw [if_pos rfl, ord]
      exact (rooms.1 sign j z hz l).symm
    obtain ⟨r, hr⟩ := (background sign j l).sample_representative hz
    exact (hr []).trans (value r)
  · intro sign j l z hz
    have value (r : RepresentativeAt (Q.core.logarithm sign j l) mark (t.input z)) :
        r.value = (t.geometry.determination sign j).logarithm l z := by
      revert r
      rw [Q.logarithm_frame]
      intro r
      have tag : r.representative = mark := r.same_lift
      change flagLogarithms E r.representative (t.input z) l = _
      rw [tag]
      change flagLogVector F (E.background (complexOrdinaryPart (t.input z)))
        (flagFreeLog (some t.path) (t.input z)) l = _
      rw [ord, (localMark sign j z hz).2]
      let D := chartDetermination E t.path t.ordinary.value t.ordinary.domain
        t.ordinary.domain_open t.ordinary.holomorphic
      have range := I.room_subset_chartFramePreimage sign j hz
      have chartDom : z ∈ D.domain := ⟨t.geometry.path_domain sign j hz, range.1, range.2⟩
      exact (sameFreeLog_determination_values_at t.path t.path rfl D
        (t.geometry.determination sign j) z chartDom (t.geometry.domain_inside sign j hz)
        (funext (rooms.1 sign j z hz)) l).symm
    obtain ⟨r, hr⟩ := (logarithm sign j l).sample_representative hz
    exact (hr []).trans (value r)

#print axioms chartFrame_flagEvaluation_of_continuedMark

end Hilbert16.FramePolynomial.ChartRoomAssembly
