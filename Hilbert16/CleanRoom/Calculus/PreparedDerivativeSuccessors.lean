import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.DerivativeSuccessorRequest
import Hilbert16.CleanRoom.Calculus.PreparedDerivativeFamilies
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.Separation.SuccessorFamilies
/-! # Exact prepared successors for differentiated packets

Prepare the derivative request at the reached base answer. On the common
tail of the base successor, the same tests and marks give the derivative
reply with its numerical bounds and room inclusions.
Source: `03-separation.tex:91–112,142–172,1335–1392`; `04-calculus.tex:46–77,245–313`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.IndependentDerivatives Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {symbols : OwningDerivativeSymbols C} {slot : ComplexDerivativeSlot (n + k)}
  {K : DerivativeConstruction C symbols slot}

namespace PreparedDerivativeAnswer

variable {P : PreparedTerminalSuccessors D}
  {cover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines K.evaluationMap.evaluateOn}
  {cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType}
  {reads : PreparationReadsWords K.evaluationMap.prepare}

theorem family_geometry (a : PreparedDerivativeAnswer P K) (S : ControlledHistoryFamily D (P.request a.base))
    (h : P.admits a.base S) (i : ℕ) :
    ((a.family cover cutoffs reads S h).family.test i).geometry = (S.family.test i).geometry :=
  (S.family.test i).weaken_geometry_of_backstep
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans a.prepared)) rfl

theorem family_lift (a : PreparedDerivativeAnswer P K) (S : ControlledHistoryFamily D (P.request a.base))
    (h : P.admits a.base S) (i : ℕ) :
    ((a.family cover cutoffs reads S h).evaluation i).lift = (S.evaluation i).lift :=
  K.evaluationMap.evaluateOverlay_lift a.prepared (S.evaluation i)

end PreparedDerivativeAnswer

set_option maxHeartbeats 6000000 in
/-- The selected base preparations transport to one additional
derivative, keeping the same shifts and numerical losses. -/
def PreparedTerminalSuccessors.derivative (P : PreparedTerminalSuccessors D) (K : DerivativeConstruction C symbols slot)
    (cover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines K.evaluationMap.evaluateOn)
    (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType)
    (reads : PreparationReadsWords K.evaluationMap.prepare) :
    PreparedTerminalSuccessors (derivativeDataOf C D symbols slot K cover cutoffs reads) where
  Answer := PreparedDerivativeAnswer P K
  request := PreparedDerivativeAnswer.working
  admits := fun a => a.admits cover cutoffs reads
  exact := fun a _ h => a.admits_exact cover cutoffs reads h
  certified := fun a _ h => a.admits_certified cover cutoffs reads h
  growth := fun a _ h _ fits => a.admits_growth cover cutoffs reads h fits
  tail := fun a S h N => a.admits_tail cover cutoffs reads h N
  nextBeyond := by
    intro a R' lead later room fits
    let rNext := R'.withRoom a.reading.ordinary
    let Rb := (derivNextRequest D K (P.request a.base) rNext).withRoom (P.request a.base).ordinary
    obtain ⟨parentExt, parentFits, requested, askedJoins, resolved⟩ :=
      derivative_successor_request D K (R := a.working) rfl a.prepared a.joins later room fits
    obtain ⟨k, shift, shift0, pastLead, refined, ext, fit, joins, collar, serve⟩ :=
      P.nextBeyond a.base Rb lead parentExt rfl parentFits
    let a' : PreparedDerivativeAnswer P K :=
      ⟨k, rNext, requested.trans refined, joins.trans askedJoins⟩
    obtain ⟨refines, extension, fitted, retained, window⟩ := resolved (P.request k) refined ext fit joins collar
    have advance : a'.working.backstep + lead ≤ shift := pastLead
    refine ⟨a', shift, shift0, advance, refines, extension, fitted, retained, window, ?_⟩
    intro cap cap0 old selected clock
    obtain ⟨S, prior, oldBounds, rfl⟩ := selected
    have oldClock : ClockValuesAtMost S.family.threshold 0 := clock
    obtain ⟨N, next, nextAdmitted, _, floor, same, expressions, listed, phase, _, rates, clock', angles, caps,
      rooms⟩ := serve cap cap0 S prior oldClock
    obtain ⟨bounds, common, losses, estimates⟩ := a'.admits_on_rates cover cutoffs reads next nextAdmitted rates
    let nextOverlay := a'.family cover cutoffs reads next nextAdmitted
    let output := { nextOverlay with bounds := RateFamily.bounds bounds }
    have outAdmitted : a'.admits cover cutoffs reads output := ⟨next, nextAdmitted, output.bounds, rfl⟩
    let oldOverlay := a.family cover cutoffs reads S prior
    have oldGeo i : (oldOverlay.family.test i).geometry = (S.family.test i).geometry :=
      a.family_geometry (reads := reads) S prior i
    have newGeo i : (output.family.test i).geometry = (next.family.test i).geometry :=
      a'.family_geometry (reads := reads) next nextAdmitted i
    have ready : SelectedReplyEstimates output :=
      ⟨losses, bounds.threshold, common, fun _ _ h => h.2.2⟩
    refine ⟨N, output, outAdmitted, a'.admits_exact cover cutoffs reads outAdmitted, ?_, ?_,
      expressions, listed, ?_, ready, estimates, clock', ?_, ?_, ?_⟩
    · exact floor.mono fun i paid => by
        change (next.family.test i).workingAnchor - (P.request k).backstep - 2 ≤
          (output.family.test i).geometry.commonStart
        rwa [newGeo]
    · intro i
      obtain ⟨paths, shiftEq, lifts, kept⟩ := same i
      have paths' : SamePacketPath (oldOverlay.family.test (i + N)) (output.family.test i) := paths
      refine ⟨paths', shiftEq, ?_, fun sign j hj => ?_⟩
      · change (output.evaluation i).lift = (oldOverlay.evaluation (i + N)).lift
        exact (a'.family_lift (reads := reads) next nextAdmitted i).trans (lifts.trans (a.family_lift (reads := reads) S prior (i + N)).symm)
      · have before : j ∈ (P.request a.base).retainedJoins := hj
        obtain ⟨epsilon, good, collar⟩ := kept sign j before
        refine ⟨?_, ?_, ?_⟩
        · change (output.family.test i).geometry.epsilon j = (oldOverlay.family.test (i + N)).geometry.epsilon j
          rw [newGeo, oldGeo]
          exact epsilon
        · intro u nextStart oldStart
          change ((output.family.test i).geometry.room sign j).start < u at nextStart
          change ((oldOverlay.family.test (i + N)).geometry.room sign j).start < u at oldStart
          change ((output.family.test i).geometry.room sign j).good u =
            ((oldOverlay.family.test (i + N)).geometry.room sign j).good u
          rw [newGeo] at nextStart
          rw [oldGeo] at oldStart
          rw [newGeo, oldGeo]
          exact good u nextStart oldStart
        · intro z inCollar oldStart
          change z ∈ ((output.family.test i).geometry.room sign j).collar at inCollar
          change ((oldOverlay.family.test (i + N)).geometry.room sign j).start < z.re at oldStart
          change z ∈ ((oldOverlay.family.test (i + N)).geometry.room sign j).collar
          rw [newGeo] at inCollar
          rw [oldGeo] at oldStart ⊢
          exact collar z inCollar oldStart
    · obtain ⟨c, U, pays⟩ := phase
      refine ⟨c, U, fun i sign j z here past => ?_⟩
      rw [newGeo i] at here ⊢
      exact pays i sign j z here past
    · intro i j
      change (output.family.test i).geometry.epsilon j ≤ (oldOverlay.family.test (i + N)).geometry.epsilon j
      rw [newGeo, oldGeo]
      exact angles i j
    · intro i j used
      change (output.family.test i).geometry.epsilon j ≤ cap j
      rw [newGeo]
      exact caps i j used
    · intro i sign j z here
      change z ∈ ((output.family.test i).geometry.room sign j).domain at here
      change z ∈ ((oldOverlay.family.test (i + N)).geometry.room sign j).domain
      rw [newGeo] at here
      rw [oldGeo]
      exact rooms i sign j here

#print axioms PreparedTerminalSuccessors.derivative

end Hilbert16.CleanRoom.JointGrowth
