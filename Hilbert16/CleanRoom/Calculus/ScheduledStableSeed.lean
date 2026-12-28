import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledWorkingPlans
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # A single scalar plan on each finite request class

Take the smaller ordinary room and the Taylor order before the angles.
Use the unit controls to name the class, so its selected model and
reserve bound apply to every numerical choice of that class.
Source: `03-separation.tex:91–147,191–205,1335–1354`,
`04-calculus.tex:34–77,199–241,704–817,927–939,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {Y : Fin v → FrameAtom C} {g : Fin v → PacketRequest m n k b → ℝ}
  (D : PreparedListAnswerData V Y g)

set_option maxHeartbeats 2600000 in
theorem stableSeed (initial : D.MeasuredFirst)
    (shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q) (e : Fin v)
    (inside : (Y e).core.realDomain ⊆ C.realDomain)
    (opened : IsOpen near) (centre : Blueprint.complexify b ∈ near)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    let P := D.cappedMember shape e inside cap positive
    ∃ first : PacketRequest m n k b → P.Answer, (∀ R, PaysFiniteRequest R (P.working (first R))) ∧
      (∀ R, (P.working (first R)).retainedJoins = R.retainedJoins) ∧
      (∀ R, (P.working (first R)).ordinary.larger ⊆ near) ∧ (∀ R, 10 ≤ (P.working (first R)).taylorOrder) ∧
      (∀ R, (P.working (first R)).safeIntervalLength ≤ 1) ∧
      SelectedPlanBounds (fun R => P.working (first R)) (fun R => P.reserve (first R)) := by
  intro P
  classical
  choose room sub within _ using fun O : OrdinaryRoom n b => O.bounded_refinement_within near opened centre
  let W (R : PacketRequest m n k b) :=
    { shortColumnRequest R with ordinary := room R.ordinary, taylorOrder := max R.taylorOrder 10 }
  have paid (R : PacketRequest m n k b) : PaysFiniteRequest R (W R) := by
    have small : (room R.ordinary).smaller ⊆ R.ordinary.smaller :=
      (subset_closure.trans (room R.ordinary).closure_inside).trans (sub _)
    have large : (room R.ordinary).larger ⊆ R.ordinary.larger :=
      (sub _).trans (subset_closure.trans R.ordinary.closure_inside)
    exact ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, subset_rfl, le_rfl, le_max_left _ _, le_rfl, small, large, fun _ h => h⟩,
      fun _ h => h, min_le_left _ _, le_rfl⟩
  have stable {R Q : PacketRequest m n k b} (same : R.SameBeforeCeiling Q) :
      (W R).SameBeforeCeiling (W Q) :=
    ⟨same.labels, same.retainedJoins, same.domainUses, same.derivatives, same.transitions, same.normalizations,
      same.jetOrder, congrArg (max · 10) same.taylorOrder, same.angularBufferPowers,
      congrArg (min · 1) same.safeIntervalLength, same.collarWindowConstant, congrArg room same.ordinary,
      same.ordinaryDomainRequirements⟩
  let cls R := (initial R).choose
  let group R := cls (W R).unitControls
  let low R := (W R).lowerAngles (group R).ceiling (group R).ceiling_positive
  let price (R : PacketRequest m n k b) (j : Fin m) : ℝ := min (cap j) ((group R).ceiling j)
  have pick (R) : ∃ a : P.Answer, PaysFiniteRequest R (P.working a) ∧
      (P.working a).retainedJoins = R.retainedJoins ∧ (P.working a).ordinary.larger ⊆ near ∧
      10 ≤ (P.working a).taylorOrder ∧ (P.working a).safeIntervalLength ≤ 1 ∧
      (group R).model.SameBeforeCeiling (P.working a) ∧ P.reserve a ≤ (group R).reserveBound ∧
      ∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j ≤ price R j → (P.working a).maximumJoinEpsilon j =
        R.maximumJoinEpsilon j := by
    have same : (W R).unitControls.SameBeforeCeiling (low R) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨x, Q, on, common, later, joins, _, _, _, model, bounded⟩ :=
      (group R).select (low R) same (fun j _ => (W R).lowerAngles_below _ _ j)
    let a : P.Answer := ⟨(x, (D.working x).controls.ordinary), D.on_subset x _ _ (subset_univ _) on,
      subset_rfl, subset_rfl⟩
    have read : P.working a = Q.lowerAngles cap positive :=
      congrArg (fun z => z.lowerAngles cap positive) (common e)
    have pay := (((W R).pays_lowerAngles _ _).trans (pays_of_later later)).trans (Q.pays_lowerAngles cap positive)
    refine ⟨a, ?_⟩
    rw [read]
    refine ⟨(paid R).trans pay, joins, (refines_iff.mp pay.refines).1.larger.trans (within R.ordinary),
      (le_max_right _ _).trans (refines_iff.mp pay.refines).1.taylor,
      pay.safe.trans (min_le_right _ _), model.trans (Q.sameBeforeCeiling_lowerAngles cap positive),
      bounded, fun j held small => ?_⟩
    have eq : Q.maximumJoinEpsilon j = R.maximumJoinEpsilon j :=
      (le_antisymm (later.1.2.2.2.2.2.1 j) (later.2.1 j held)).trans (min_eq_left (le_min_iff.mp small).2)
    change min (Q.maximumJoinEpsilon j) (cap j) = _
    rw [eq, min_eq_left (le_min_iff.mp small).1]
  choose first payment joins roomOK orders safe model reserve angles using pick
  refine ⟨first, payment, joins, roomOK, orders, safe, fun R => ?_⟩
  refine ⟨(group R).reserveBound, price R, fun j => lt_min (positive j) ((group R).ceiling_positive j),
    fun Q same => ?_⟩
  have eq := (stable same).unitControls_eq
  have modEq : (group Q).model = (group R).model := congrArg (fun U => (cls U).model) eq
  have reserveEq := congrArg (fun U => (cls U).reserveBound) eq
  have priceEq : price R = price Q := by unfold price group; rw [eq]
  exact ⟨(model R).symm.trans (modEq ▸ model Q), ((reserve Q).trans_eq reserveEq).trans (le_max_left _ _),
    fun j held below => angles Q j held (priceEq ▸ below)⟩

#print axioms stableSeed

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
