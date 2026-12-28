import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularScheduledRoomTransport
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWordInitial
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
/-! # Choosing a finite phase before the common angles

A retained derivative can ask for more operand labels when a
transition is closed. Select all those demands with their initial
ceilings. A single smaller cap and box then make every chosen edge
a continuation preserving all earlier joins.
Source: `03-separation.tex:91–112,132–147,191–205,1053–1115`;
`04-calculus.tex:34–77,223–241,356–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure (laterRequestExtension_trans)
open private refines_scheduledWindowRequest later_scheduledWindowRequest
  from Hilbert16.CleanRoom.Calculus.AngularScheduledRoomTransport

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ} {V : ServedChart C}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {P P' : ScheduledScalarData carrier Out growth}

/-- The output record of the finite request before the numerical cap
for the whole schedule is fixed. -/
structure InitialScalarChoice (P : ScheduledScalarData carrier Out growth) (R : PacketRequest m n k b) where
  answer : P.Answer
  ceiling : Fin m → ℝ
  positive : ∀ j, 0 < ceiling j
  advance : LaterRequestExtension (R.lowerAngles ceiling positive) (P.working answer)
  joins : (P.working answer).retainedJoins = R.retainedJoins
  names : (P.working answer).ordinaryDomainRequirements = R.ordinaryDomainRequirements
  fit : FitsAll Out (P.working answer).ordinary (P.working answer)

def ScheduledScalarData.InitialFits (P : ScheduledScalarData carrier Out growth) : Prop :=
  ∀ R, Nonempty (InitialScalarChoice P R)

theorem PreparedListAnswerData.InitialWithNames.scalar {S : PreparedListAnswerData V L G}
    (initial : S.InitialWithNames) (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v) :
    (S.scheduledScalar shape e).InitialFits := by
  intro R
  let P := S.scheduledScalar shape e
  obtain ⟨cls, names⟩ := initial R
  obtain ⟨a, W, on, same, advance, joins, _, _, _, model, _⟩ :=
    cls.select (R.lowerAngles cls.ceiling cls.ceiling_positive)
      (R.sameBeforeCeiling_lowerAngles cls.ceiling cls.ceiling_positive)
      (fun j _ => R.lowerAngles_below cls.ceiling cls.ceiling_positive j)
  have here := S.on_subset a univ {e} (subset_univ _) on
  let picked : P.Answer := ⟨(a, (S.working a).controls.ordinary), here, subset_rfl, subset_rfl⟩
  have work : P.working picked = W := same e
  refine ⟨⟨picked, cls.ceiling, cls.ceiling_positive, ?_, ?_, ?_, (S.fits a e here).1⟩⟩
  · exact work.symm ▸ advance
  · exact (congrArg PacketRequest.retainedJoins work).trans joins
  · exact (congrArg PacketRequest.ordinaryDomainRequirements work).trans
      (model.ordinaryDomainRequirements.trans names)

theorem ScheduledScalarData.InitialFits.withCarrier (initial : P.InitialFits) (Y : FamilyCarrier Out)
    (room : Y.room = carrier.room) (background : Y.background = carrier.background)
    (power : Y.sidePower = carrier.sidePower) : (P.withCarrier Y room background power).InitialFits := by
  intro R
  obtain ⟨a⟩ := initial R
  exact ⟨⟨a.answer, a.ceiling, a.positive, a.advance, a.joins, a.names, a.fit⟩⟩

namespace InitialScalarChoice

variable {R : PacketRequest m n k b}

theorem paid (a : InitialScalarChoice P R) : PaysFiniteRequest R (P.working a.answer) :=
  (R.pays_lowerAngles a.ceiling a.positive).trans (pays_of_later a.advance)

/-- The final cap is chosen below the finitely many output ceilings.
The held ceilings on the restricted requests are then identical. -/
theorem later (a : InitialScalarChoice P R) (O : OrdinaryRoom n b)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (below : ∀ j, cap j ≤ (P.working a.answer).maximumJoinEpsilon j) :
    LaterRequestExtension (scheduledWindowRequest O cap positive R)
      (scheduledWindowRequest O cap positive (P.working a.answer)) := by
  refine ⟨refines_scheduledWindowRequest a.paid.refines O cap positive, fun j _ => ?_, a.advance.2.2⟩
  exact (min_le_right _ _).trans (le_min (below j) le_rfl)

end InitialScalarChoice

/-- A phase edge before the final common restriction. -/
structure FinitePhase (P : ScheduledScalarData carrier Out growth) (parent : P.Answer)
    (ask : PacketRequest m n k b) extends
    InitialScalarChoice P (withPhase ask ((P.working parent).backstep + 1)) where
  extension : LaterRequestExtension (P.working parent) ask
  names_eq : ask.ordinaryDomainRequirements = (P.working parent).ordinaryDomainRequirements

theorem ScheduledScalarData.InitialFits.phase (initial : P.InitialFits) (parent : P.Answer)
    (ask : PacketRequest m n k b) (extension : LaterRequestExtension (P.working parent) ask)
    (names : ask.ordinaryDomainRequirements = (P.working parent).ordinaryDomainRequirements) :
    Nonempty (FinitePhase P parent ask) := by
  obtain ⟨chosen⟩ := initial (withPhase ask ((P.working parent).backstep + 1))
  exact ⟨⟨chosen, extension, names⟩⟩

/-- All fresh choices have been made when the common room and contour
vector are imposed on this edge. -/
def FinitePhase.onWindow {parent : P.Answer} {ask : PacketRequest m n k b}
    (S : FinitePhase P parent ask) (parent' answer' : P'.Answer)
    (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (hp : P'.working parent' = scheduledWindowRequest O cap positive (P.working parent))
    (ha : P'.working answer' = scheduledWindowRequest O cap positive (P.working S.answer))
    (inside : O.larger ⊆ (P.working S.answer).ordinary.larger)
    (below : ∀ j, cap j ≤ (P.working S.answer).maximumJoinEpsilon j) :
    ScheduledPhaseSelection P' parent' (scheduledWindowRequest O cap positive ask) where
  answer := answer'
  paid := by
    rw [hp, ha]
    exact ⟨refines_scheduledWindowRequest S.paid.refines O cap positive, S.paid.buffers, S.paid.safe, S.paid.collar⟩
  extension := by
    rw [hp, ha]
    exact laterRequestExtension_trans (later_scheduledWindowRequest (withPhase_later _ S.extension) O cap positive)
      (S.later O cap positive below)
  joins := by
    rw [ha]
    exact S.joins
  fit := by
    rw [ha]
    exact subset_rfl
  ordinary := by
    rw [hp, ha]
    have fit : FitsAll Out O (scheduledWindowRequest O cap positive (P.working S.answer)) :=
      S.fit.demands (closure_mono inside) subset_rfl (fun _ h => h) (fun _ h => h)
    refine fit.over fun U named fresh => ?_
    have names : (P.working S.answer).ordinaryDomainRequirements =
        (P.working parent).ordinaryDomainRequirements := S.names.trans S.names_eq
    exact (fresh (names ▸ (show U ∈ (P.working S.answer).ordinaryDomainRequirements from named))).elim

#print axioms PreparedListAnswerData.InitialWithNames.scalar
#print axioms InitialScalarChoice.later
#print axioms FinitePhase.onWindow

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
