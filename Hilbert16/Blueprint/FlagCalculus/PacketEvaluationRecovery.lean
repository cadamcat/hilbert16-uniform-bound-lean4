import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RepresentativeProjections
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PreparationRooms.Pending.Identity
/-! # Old packet evaluations from retained raw representative metadata -/

noncomputable section

namespace Hilbert16.Blueprint

/-- A newly constructed packet retains the original representative
metadata at EVERY raw prefix. Backgrounds, logarithms and cutoffs also
retain their actual values. This is stronger than an identity of central
functions and is checked on the constructed representative types.
Source: 04-calculus.tex:90–127,245–313,1006–1105. -/
structure PacketRepresentativeProjection {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C Q : PacketCore Tag F n b) where
  raw : ∀ sign α, LiftedRepresentativeProjection (C.raw sign α) (Q.raw sign α)
  background : ∀ sign j l,
    LiftedRepresentativeProjection (C.background sign j l) (Q.background sign j l)
  background_value : ∀ sign j l r x, x ∈ (Q.background sign j l).domain r →
    (C.background sign j l).value ((background sign j l).representative r) x =
      (Q.background sign j l).value r x
  logarithm : ∀ sign j l,
    LiftedRepresentativeProjection (C.logarithm sign j l) (Q.logarithm sign j l)
  logarithm_value : ∀ sign j l r x, x ∈ (Q.logarithm sign j l).domain r →
    (C.logarithm sign j l).value ((logarithm sign j l).representative r) x =
      (Q.logarithm sign j l).value r x
  backgroundRaw : ∀ l sign α,
    LiftedRepresentativeProjection ((C.backgroundAtlas l).raw sign α)
      ((Q.backgroundAtlas l).raw sign α)
  backgroundRaw_value : ∀ l sign α r x, x ∈ ((Q.backgroundAtlas l).raw sign α).domain r →
    ((C.backgroundAtlas l).raw sign α).value
      ((backgroundRaw l sign α).representative r) x =
        ((Q.backgroundAtlas l).raw sign α).value r x
  cutoffIndex : C.Cutoff → Q.Cutoff
  cutoff : ∀ c, LiftedRepresentativeProjection (C.cutoff c) (Q.cutoff (cutoffIndex c))
  cutoff_value : ∀ c r x, x ∈ (Q.cutoff (cutoffIndex c)).domain r →
    (C.cutoff c).value ((cutoff c).representative r) x =
      (Q.cutoff (cutoffIndex c)).value r x

namespace PacketRepresentativeProjection

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b}

/-- Recover all original raw functions and their independent jets from
the stored representative metadata, using the same actual input and bands.
The old and new raw VALUES need not be equal.
Source: 04-calculus.tex:90–127,1006–1105. -/
def recover (M : PacketRepresentativeProjection C Q) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation Q T) : PacketEvaluation C T where
  domain := E.domain
  domain_open := E.domain_open
  raw := fun sign α => (M.raw sign α).recover (E.raw sign α)
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  lift := E.lift
  root_lifts := by
    have hfirst : C.firstBand = Q.firstBand :=
      Fin.ext (C.firstBand_zero.trans Q.firstBand_zero.symm)
    rw [hfirst]
    exact E.root_lifts
  raw_lift := E.raw_lift
  background := fun sign j l => (M.background sign j l).recover (E.background sign j l)
  logarithm := fun sign j l => (M.logarithm sign j l).recover (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := by
    intro sign j l z hz
    rw [(M.background sign j l).recover_jet_eq (M.background_value sign j l)
      (E.background sign j l) [] z hz]
    exact E.background_identity sign j l z hz
  logarithm_identity := by
    intro sign j l z hz
    rw [(M.logarithm sign j l).recover_jet_eq (M.logarithm_value sign j l)
      (E.logarithm sign j l) [] z hz]
    exact E.logarithm_identity sign j l z hz
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := fun l sign α => (M.backgroundRaw l sign α).recover (E.backgroundRaw l sign α)
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := by
    intro l sign j word z hz
    rw [(M.backgroundRaw l sign ⟨j.castSucc, 0⟩).recover_jet_eq
      (M.backgroundRaw_value l sign ⟨j.castSucc, 0⟩) (E.backgroundRaw l sign ⟨j.castSucc, 0⟩)
      word z (E.background_zero_prefix l sign j hz)]
    rw [(M.background sign j l).recover_jet_eq (M.background_value sign j l)
      (E.background sign j l) word z hz]
    exact E.background_zero_value l sign j word z hz
  requested_domains := E.requested_domains
  cutoffDomain := fun c => E.cutoffDomain (M.cutoffIndex c)
  cutoff := fun c => (M.cutoff c).recover (E.cutoff (M.cutoffIndex c))

theorem recover_lifts (M : PacketRepresentativeProjection C Q) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation Q T) : (M.recover E).lift = E.lift := rfl

/-- The recovered evaluation on the same test. -/
def recoverEvaluate (M : PacketRepresentativeProjection C Q) (R : PacketRequest m n k b)
    (T : PacketTest F n b R) (E : PacketEvaluation Q T) :
    PacketEvaluation C (T.weaken R.refines_refl) :=
  (M.recover E).weaken R.refines_refl

/-- The recovered evaluation on a base test, placed on the overlay of the demand onto the base
request. -/
def recoverOverlayEvaluate (M : PacketRepresentativeProjection C Q) :
    PreparedOverlayEvaluate Q C id PacketRequest.refines_refl :=
  fun R _ hPO _ E =>
    (M.recover E).weaken (PacketRequest.overlay_refines_right (R.refines_refl.trans hPO))

/-- Recovering the original representatives keeps both domains at the
input point. Source: 03-separation.tex:91–112 and 04-calculus.tex:95–109,245–313. -/
theorem recoverEvaluate_coverage (M : PacketRepresentativeProjection C Q) :
    PreparedCoverageTransport (C := Q) (Q := C) id PacketRequest.refines_refl
      M.recoverOverlayEvaluate :=
  fun R _ hPO _ _ _ covered =>
    covered.weaken (PacketRequest.overlay_refines_right (R.refines_refl.trans hPO))

/-- Representative projections give a forward evaluator from a new
packet back to its retained original source, before target selection.
The growth and bounds transports of the recovered evaluations and the room-fit clause of the
identity preparation from the new packet to the source are inputs.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def evaluationMap (M : PacketRepresentativeProjection C Q)
    (growthOfBase : PreparedGrowthTransport (C := Q) (Q := C) id PacketRequest.refines_refl
      M.recoverOverlayEvaluate (fun _ K => K))
    (boundsOfBase : PreparedBoundsTransport (C := Q) (Q := C) id PacketRequest.refines_refl
      M.recoverOverlayEvaluate (fun _ _ => 0))
    (prepare_roomFit : PreparationRoomFit Q C id) :
    PreparedPacketEvaluationMap Q C where
  prepare := id
  refines := PacketRequest.refines_refl
  controlsSame := PacketRequest.ControlsSame.refl
  evaluate := M.recoverEvaluate
  coverage := M.recoverEvaluate_coverage
  lifts := by intro R T E; rfl
  terminal_lifts := by intro R T E; rfl
  evaluateOn := M.recoverOverlayEvaluate
  evaluateOn_lift := fun _ _ _ _ _ => rfl
  evaluateOn_terminalLift := fun _ _ _ _ _ => rfl
  growthTransport := fun _ K => K
  growthTransport_raiseSideWeight := fun _ _ _ => rfl
  growthControlInvariant := fun _ _ h => ⟨fun _ => rfl, h⟩
  sideNeed := fun _ _ => 0
  sideNeed_raiseSideWeight := fun _ _ _ => rfl
  prepare_transitions := fun L R => TransitionOrigins.identity L.transitions R.transitions
  prepare_held := PreparationKeepsHeld.identity Q
  prepare_growthExtension := fun _ _ h => h
  prepare_raiseSideWeight := fun _ _ => rfl
  growthOfBase := growthOfBase
  boundsOfBase := boundsOfBase
  prepare_roomFit := prepare_roomFit
  prepare_keepsIn := PreparationKeepsFittedRoomsIn.identity C

/-- The original packet itself is a complete representative projection. -/
def identity (C : PacketCore Tag F n b) : PacketRepresentativeProjection C C where
  raw := fun _ _ => LiftedRepresentativeProjection.identity _
  background := fun _ _ _ => LiftedRepresentativeProjection.identity _
  background_value := fun _ _ _ _ _ _ => rfl
  logarithm := fun _ _ _ => LiftedRepresentativeProjection.identity _
  logarithm_value := fun _ _ _ _ _ _ => rfl
  backgroundRaw := fun _ _ _ => LiftedRepresentativeProjection.identity _
  backgroundRaw_value := fun _ _ _ _ _ _ => rfl
  cutoffIndex := id
  cutoff := fun _ => LiftedRepresentativeProjection.identity _
  cutoff_value := fun _ _ _ _ => rfl

end PacketRepresentativeProjection

#print axioms PacketRepresentativeProjection.recover
#print axioms PacketRepresentativeProjection.evaluationMap
#print axioms PacketRepresentativeProjection.identity

end Hilbert16.Blueprint
