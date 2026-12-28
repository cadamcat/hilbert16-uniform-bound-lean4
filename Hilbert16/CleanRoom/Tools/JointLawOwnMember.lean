import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffCrossLoss
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PlannedRoomFits
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FrameMaps.Pending.NumericalCrossLossTransport
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The law of a list with one more scalar which has its own plans

A scalar over the frame of a list which is not computed from the members, such as a primitive packet, has its own
plans. Every request has a plan: a later request with the demands of the scalar, closed under the children of its
transitions and at no new transition, which keeps the selected joins and the named domains, raises the orders at most
to fixed floors and reads only the data before the ceiling. A later request of a plan, read at lower angles, on a room
inside the planned room which fits it, is planned on that room, and its plan fits there. An ordinary box in the ordinary
domain of the scalar has its closed subrooms in the domains of the background coefficients. On every controlled family
of controls which extend a plan later at their own angles, in a room in the box which fits the plan, one evaluation
with bounds serves every copy of the scalar: with the given lifts and cutoffs, the canonical truncations of the plan,
its growth, only cutoff sources with their cross control, every ready column safe and column growth at all far
targets. Together with the cross
losses between the scalar and the members of any estimated list on the same family, the law of a finite list passes
to the list with the scalar appended: the old answers serve the old members, the scalar is answered by its plan at the
controls and the angles of the old answer, and the estimates of the old reply and of the scalar are read together.
Source: `03-separation.tex:91–112,132–205,1107–1115,1146–1162,1211–1254`;
`04-calculus.tex:34–77,90–158,223–241,245–354,407–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.RateFamilyPreparation
open scoped BigOperators
open private numericalLossFactorsAt_mono numericalJoinLossFactorsAt_mono path_joinCost_nonneg
  from Hilbert16.FrameMaps.Pending.NumericalCrossLossTransport

variable {Tag : Type} {m n k u v w : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {ι : Type}

/-- The planned requests and fitting room of an independent member.
The same finite plans can be read with bounds on all ready columns or
with bounds on its good column windows.
Source: `03-separation.tex:91–112,132–172,1146–1162`; `04-calculus.tex:34–77,90–158`. -/
structure OwnPlanRequests (Z : FrameAtom C) where
  plan : PacketRequest m n k b → PacketRequest m n k b
  plan_later : ∀ R, LaterRequestExtension R (plan R)
  plan_closed : ∀ R, ClosedDemands Z.core (plan R)
  plan_transitions : ∀ R, ∀ t ∈ (plan R).transitions, t ∈ R.transitions
  plan_joins : ∀ R, (plan R).retainedJoins = R.retainedJoins
  plan_named : ∀ R, (plan R).ordinaryDomainRequirements = R.ordinaryDomainRequirements
  plan_items : ∀ {R R' : PacketRequest m n k b}, R.SameItems R' → (plan R).SameItems (plan R')
  plan_listItems : ∀ {R R' : PacketRequest m n k b}, R.SameListItems R' → (plan R).SameListItems (plan R')
  plan_before : ∀ {R R' : PacketRequest m n k b}, R.SameBeforeCeiling R' → (plan R).SameBeforeCeiling (plan R')
  jetFloor : ℕ
  taylorFloor : ℕ
  plan_floor : ∀ R, jetFloor ≤ (plan R).jetOrder ∧ taylorFloor ≤ (plan R).taylorOrder
  plan_orders : ∀ R, (plan R).jetOrder ≤ max R.jetOrder jetFloor ∧ (plan R).taylorOrder ≤ max R.taylorOrder taylorFloor
  plan_keeps : ∀ (R₀ : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j) (R₁ : PacketRequest m n k b),
    LaterRequestExtension ((plan R₀).lowerAngles c positive) R₁ → R₁.ordinary.larger ⊆ (plan R₀).ordinary.larger →
    OrdinaryRoomFits Z.core ((plan R₀).withRoom R₁.ordinary) R₁ → (plan R₁).ordinary = R₁.ordinary
  plan_fits : ∀ (R₀ : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j) (R₁ : PacketRequest m n k b),
    LaterRequestExtension ((plan R₀).lowerAngles c positive) R₁ → R₁.ordinary.larger ⊆ (plan R₀).ordinary.larger →
    OrdinaryRoomFits Z.core ((plan R₀).withRoom R₁.ordinary) R₁ →
    OrdinaryRoomFits Z.core ((plan R₀).withRoom R₁.ordinary) (plan R₁)
  box : Set (ComplexSpace n)
  box_open : IsOpen box
  box_germ : (fun j => (b j : ℂ)) ∈ box
  box_ordinary : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ box → t ∈ Z.core.ordinaryDomain
  background_fits : ∀ (O : OrdinaryRoom n b) (R : PacketRequest m n k b), closure O.larger ⊆ box →
    BackgroundRoomFits Z.core (PacketRequest.empty O) R

/-- The own plans of a scalar over the frame of a chart: a plan of every request, later and closed, which keeps the
selected joins, the named domains and the transitions, raises the orders at most to fixed floors and reads only the
data before the ceiling; a later request of a plan at lower angles on a room inside the planned room which fits it is
planned on that room, and its plan fits there; a box in the ordinary domain with the backgrounds; and on every family of
controls which extend a plan at their angles, in a room in the box which fits the plan, one evaluation for all copies.
Source: `03-separation.tex:91–112,132–205,1146–1162`; `04-calculus.tex:34–77,90–158,223–241,407–429`. -/
structure OwnPlans (V : ServedChart C) (Z : FrameAtom C) (g : PacketRequest m n k b → ℝ) extends OwnPlanRequests Z where
  reply : ∀ (O J : PacketRequest m n k b) (closed : ClosedDemands Z.core J),
    (∃ R₀, J = (plan R₀).lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive) →
    LaterRequestExtension J (O.withItems J) → FitsAll Z.core O.ordinary J → closure O.ordinary.larger ⊆ box →
    ∀ {u : ℕ} {ι : Type} (A : ControlledPacketTests F b O ι), A.InAngularRooms → V.carrier.Carries A →
    CommonFar A A.threshold →
    ∀ seed : ∀ (e : Fin (u + 1)) i, PacketFlagEvaluation Z.core ((A.withItems J).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) →
    ∃ (E : ∀ i, PacketEvaluation Z.core ((A.withItems J).test i))
      (D : DifferentiatedPacketBounds (A.withItems J) E),
      (∀ e i, (E i).lift = (seed e i).lift) ∧
      (∀ e i c word z, z ∈ (E i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
        ((E i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z) ∧
      (∀ t ht, (D.transition t ht).truncation = (closed.cuts (O := O)).truncation t ht) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        (closed.cuts (O := O)).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ Q, Q.Refines (O.withItems J) → PacketLabelGrowth (A.withItems J) E Q (g Q)) ∧
      (∀ d ∈ D.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems J) D ∧
      ∀ i u, (A.test i).geometry.commonStart < u → D.threshold.Ready (A.test i).path u →
        SafeColumn (E i) D.threshold D.constant u

/-- The cross losses of a scalar with every estimated list on a family with rate and gap comparisons, for bounds of
the scalar with only cutoff sources and with their cross control: past one threshold and at one constant, the losses
of each member of the list at the sources of the scalar, and of the scalar at the sources of each member, with the
join weight of the list.
Source: `03-separation.tex:174–205`; `04-calculus.tex:46–77,407–429`. -/
def OwnCrossLosses (Z : FrameAtom C) : Prop :=
  ∀ {u : ℕ} {W : ListRequest m n k u b} {ι : Type} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin u → FrameAtom C} (B : OwnEstimates W A L) (J : PacketRequest m n k b)
    {E : ∀ i, PacketEvaluation Z.core ((A.withItems J).test i)} (D : DifferentiatedPacketBounds (A.withItems J) E),
    CommonFar A A.threshold → A.InAngularRooms →
    (∀ d ∈ D.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) →
    (∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none) →
    NumericalChartFrameCrossControl (A.withItems J) D →
    ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧ ∀ e,
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, CrossLossBetween (B.bounds e) D src
        ⟨(B.bounds e).threshold.comparisons ++ D.threshold.comparisons ++ H.comparisons⟩ ε c B.joinWeight) ∧
      ∀ src : PacketSourceIndex (B.bounds e).toUniformPacketBounds, CrossLossBetween D (B.bounds e) src
        ⟨D.threshold.comparisons ++ (B.bounds e).threshold.comparisons ++ H.comparisons⟩ ε c B.joinWeight

/-- **The cross losses of a scalar with every estimated list hold**: the members of an estimated list have only cutoff
sources and the cutoff control past the threshold of the list, and the scalar has only cutoff sources and its cross
control. Source: `03-separation.tex:174–191`; `04-calculus.tex:46–77,407–415`. -/
theorem ownCrossLosses (Z : FrameAtom C) : OwnCrossLosses Z := by
  intro _ _ _ _ _ B J _ D rates _ _ own control ε positive
  exact B.crossLosses_of_cutoffs B.cutoff_control B.cutoff_sources J D rates own control ε positive

section Losses

variable {K K' : PacketCore Tag F n b} {Q S S' : PacketRequest m n k b} {A : ControlledPacketTests F b Q ι}
  {E : ∀ i, PacketEvaluation K ((A.withItems S).test i)} {E' : ∀ i, PacketEvaluation K' ((A.withItems S').test i)}

/-- A larger constant and a stronger readiness keep a cross loss. -/
theorem CrossLossBetween.mono {B : DifferentiatedPacketBounds (A.withItems S) E}
    {B' : DifferentiatedPacketBounds (A.withItems S') E'} {src : PacketSourceIndex B'.toUniformPacketBounds}
    {H H' : RateThreshold m} {ε c c' w : ℝ} (loss : CrossLossBetween B B' src H ε c w) (le : c ≤ c')
    (ready : ∀ i v, H'.Ready (A.test i).path v → H.Ready (A.test i).path v) :
    CrossLossBetween B B' src H' ε c' w := by
  refine ⟨fun none z hz here => ?_, fun j some z hz here => ?_⟩
  · have positive := (src.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active hz)
      (PacketSourceIndex.ready_of_mem_active hz) hz.2).le
    exact numericalLossFactorsAt_mono le_rfl le positive (loss.1 none z hz (ready _ _ here))
  · exact numericalJoinLossFactorsAt_mono le_rfl le
      (path_joinCost_nonneg ((A.withItems S').test src.member) src.sign src.band j
        (PacketSourceIndex.mem_room_of_mem_active hz)) (loss.2 j some z hz (ready _ _ here))

end Losses

/-- The joint estimates of an estimated list with one more scalar in front, which has its own bounds on the family:
only cutoff sources, one common column in each ready interval, and the cross losses with the list.
Source: `03-separation.tex:149–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
def OwnEstimates.consOwnWithColumns {W : ListRequest m n k u b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin u → FrameAtom C} (B : OwnEstimates W A L) {Z : FrameAtom C} {J : PacketRequest m n k b}
    {E : ∀ i, PacketEvaluation Z.core ((A.withItems J).test i)} (D : DifferentiatedPacketBounds (A.withItems J) E)
    (rates : CommonFar A A.threshold)
    (cutoffs : ∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none)
    (threshold : RateThreshold m) (names : CommonFar A threshold)
    (oldReady : B.threshold.comparisons ⊆ threshold.comparisons)
    (newReady : D.threshold.comparisons ⊆ threshold.comparisons)
    (columns : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), threshold.Ready (A.test i).path u) →
      ∃ u ∈ Icc a (a + W.controls.safeIntervalLength), SafeColumn (E i) D.threshold D.constant u ∧
        ∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant u)
    (control : CutoffFactorControl (A.withItems J) D D.threshold)
    (cross : ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧ ∀ e,
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, CrossLossBetween (B.bounds e) D src
        ⟨(B.bounds e).threshold.comparisons ++ D.threshold.comparisons ++ H.comparisons⟩ ε c B.joinWeight) ∧
      ∀ src : PacketSourceIndex (B.bounds e).toUniformPacketBounds, CrossLossBetween D (B.bounds e) src
        ⟨D.threshold.comparisons ++ (B.bounds e).threshold.comparisons ++ H.comparisons⟩ ε c B.joinWeight) :
    OwnEstimates (⟨W.controls, Fin.cons J W.items⟩ : ListRequest m n k (u + 1) b) A
      (Fin.cons Z L : Fin (u + 1) → FrameAtom C) where
  evaluation e := Fin.cases (motive := fun e => ∀ i, PacketEvaluation ((Fin.cons Z L : Fin (u + 1) → FrameAtom C) e).core
    ((A.withItems ((Fin.cons J W.items : Fin (u + 1) → PacketRequest m n k b) e)).test i)) E B.evaluation e
  bounds e := Fin.cases (motive := fun e => DifferentiatedPacketBounds
    (A.withItems ((Fin.cons J W.items : Fin (u + 1) → PacketRequest m n k b) e))
    (Fin.cases (motive := fun e => ∀ i, PacketEvaluation ((Fin.cons Z L : Fin (u + 1) → FrameAtom C) e).core
      ((A.withItems ((Fin.cons J W.items : Fin (u + 1) → PacketRequest m n k b) e)).test i)) E B.evaluation e))
    D B.bounds e
  threshold := threshold
  threshold_expressions d hd := (names d hd).mem_threshold A
  bounds_ready e i v ready := by
    refine Fin.cases ?_ (fun x => ?_) e
    · exact fun d hd => ready d (newReady hd)
    · exact B.bounds_ready x i v fun d hd => ready d (oldReady hd)
  bounds_rates e := by
    refine Fin.cases ?_ (fun x => ?_) e
    · exact fun d hd => names d (newReady hd)
    · exact B.bounds_rates x
  joinWeight := B.joinWeight
  joinWeight_nonnegative := B.joinWeight_nonnegative
  join_room e := by
    refine Fin.cases ?_ (fun x => ?_) e
    · intro src j hj
      exact absurd ((cutoffs src).symm.trans hj) (by simp)
    · exact B.join_room x
  own_losses e := by
    refine Fin.cases ?_ (fun x => ?_) e
    · exact numericalSourceLosses_of_rate_family E D rates
    · exact B.own_losses x
  cross_losses ε positive := by
    obtain ⟨c₁, H₁, c₁0, common₁, pay⟩ := B.cross_losses ε positive
    obtain ⟨c₂, H₂, c₂0, common₂, mixed⟩ := cross ε positive
    obtain ⟨c₃, H₃, named₃, event₃⟩ := D.sourceLossEvent ε positive
    have common₃ : CommonFar A H₃ := fun d held => by
      obtain ⟨t, heldT, same⟩ := named₃ d held
      rw [same]
      exact rates t heldT
    obtain ⟨c₃0, loss₃⟩ := event₃ (max 0 c₃)
      ⟨D.threshold.comparisons ++ D.threshold.comparisons ++ H₃.comparisons⟩ (le_max_right _ _)
      fun d held => List.mem_append_right _ held
    let H : RateThreshold m := ⟨H₁.comparisons ++ (H₂.comparisons ++ H₃.comparisons)⟩
    have common : CommonFar A H := fun d held => by
      rcases List.mem_append.mp held with h | h
      · exact common₁ d h
      · rcases List.mem_append.mp h with h | h
        · exact common₂ d h
        · exact common₃ d h
    let c : ℝ := max (max 0 c₃) (max c₁ c₂)
    have le₁ : c₁ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
    have le₂ : c₂ ≤ c := (le_max_right _ _).trans (le_max_right _ _)
    have le₃ : max 0 c₃ ≤ c := le_max_left _ _
    refine ⟨c, H, c₁0.trans le₁, common, fun e e' src => ?_⟩
    revert src
    refine Fin.cases ?_ (fun x => ?_) e <;> refine Fin.cases ?_ (fun y => ?_) e' <;> intro src
    · have own := self_cross D (loss₃ fun d held => List.mem_append_left _ (List.mem_append_left _ held)) src
      refine CrossLossBetween.mono (H := ⟨D.threshold.comparisons ++ D.threshold.comparisons ++ H₃.comparisons⟩)
        ⟨own.1, fun j hj => absurd ((cutoffs src).symm.trans hj) (by simp)⟩ le₃ fun i v ready d held => ?_
      rcases List.mem_append.mp held with h | h
      · exact ready d (List.mem_append_left _ h)
      · exact ready d (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))
    · refine CrossLossBetween.mono ((mixed y).2 src) le₂ fun i v ready d held => ?_
      rcases List.mem_append.mp held with h | h
      · exact ready d (List.mem_append_left _ h)
      · exact ready d (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))
    · refine CrossLossBetween.mono ((mixed x).1 src) le₂ fun i v ready d held => ?_
      rcases List.mem_append.mp held with h | h
      · exact ready d (List.mem_append_left _ h)
      · exact ready d (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))
    · refine CrossLossBetween.mono (pay x y src) le₁ fun i v ready d held => ?_
      rcases List.mem_append.mp held with h | h
      · exact ready d (List.mem_append_left _ h)
      · exact ready d (List.mem_append_right _ (List.mem_append_left _ h))
  safe_columns i a after ready := by
    obtain ⟨s, inside, safe, oldSafe⟩ := columns i a after ready
    refine ⟨s, inside, fun e => ?_⟩
    refine Fin.cases ?_ (fun x => ?_) e
    · exact safe
    · exact oldSafe x
  cutoff_sources e := by
    refine Fin.cases ?_ (fun x => ?_) e
    · exact cutoffs
    · exact B.cutoff_sources x
  cutoff_control e := by
    refine Fin.cases ?_ (fun x => ?_) e
    · exact control.mono fun i v ready d hd => ready d (newReady hd)
    · exact (B.cutoff_control x).mono fun i v ready d hd => ready d (oldReady hd)

/-- The joint estimates of an estimated list with one more scalar in front, which has its own bounds on the family:
only cutoff sources, every ready column safe, and the cross losses with the list.
Source: `03-separation.tex:149–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
def OwnEstimates.consOwn {W : ListRequest m n k u b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin u → FrameAtom C} (B : OwnEstimates W A L) {Z : FrameAtom C} {J : PacketRequest m n k b}
    {E : ∀ i, PacketEvaluation Z.core ((A.withItems J).test i)} (D : DifferentiatedPacketBounds (A.withItems J) E)
    (rates : CommonFar A A.threshold) (names : ∀ d ∈ D.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1)
    (cutoffs : ∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none)
    (every : ∀ i u, (A.test i).geometry.commonStart < u → D.threshold.Ready (A.test i).path u →
      SafeColumn (E i) D.threshold D.constant u)
    (control : CutoffFactorControl (A.withItems J) D D.threshold)
    (cross : ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧ ∀ e,
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, CrossLossBetween (B.bounds e) D src
        ⟨(B.bounds e).threshold.comparisons ++ D.threshold.comparisons ++ H.comparisons⟩ ε c B.joinWeight) ∧
      ∀ src : PacketSourceIndex (B.bounds e).toUniformPacketBounds, CrossLossBetween D (B.bounds e) src
        ⟨D.threshold.comparisons ++ (B.bounds e).threshold.comparisons ++ H.comparisons⟩ ε c B.joinWeight) :
    OwnEstimates (⟨W.controls, Fin.cons J W.items⟩ : ListRequest m n k (u + 1) b) A
      (Fin.cons Z L : Fin (u + 1) → FrameAtom C) := by
  let threshold : RateThreshold m := ⟨B.threshold.comparisons ++ D.threshold.comparisons⟩
  have numerical : CommonFar A threshold := by
    intro d hd
    obtain ⟨t, ht, same⟩ := (List.mem_append.mp hd).elim (B.threshold_expressions d) (names d)
    exact same ▸ rates t ht
  refine B.consOwnWithColumns D rates cutoffs threshold numerical
    (fun _ hd => List.mem_append_left _ hd) (fun _ hd => List.mem_append_right _ hd) ?_ control cross
  intro i a after ready
  obtain ⟨s, inside, oldSafe⟩ := B.safe_columns i a after fun s hs d hd => ready s hs d (List.mem_append_left _ hd)
  exact ⟨s, inside, every i s (after.trans_le inside.1) (fun d hd => ready s inside d (List.mem_append_right _ hd)),
    oldSafe⟩

namespace OwnPlanRequests

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (own : OwnPlanRequests Z) (S : ListAnswers V Y G)

/-- The old members which a part of the longer list reads: a given old member, and the old members of the part. -/
def reads (c₀ : Fin v) (place : Fin w → Option (Fin v)) (P : Set (Fin w)) : Set (Fin v) :=
  {x | x = c₀ ∨ ∃ e ∈ P, place e = some x}

theorem reads_mono {c₀ : Fin v} {place : Fin w → Option (Fin v)} {P P' : Set (Fin w)} (sub : P' ⊆ P) :
    reads c₀ place P' ⊆ reads c₀ place P := by
  rintro x (rfl | ⟨e, he, h⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨e, sub he, h⟩

/-- The demands of an old member are among its demands in the answer; the new scalar asks nothing of the old list.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,245–354`. -/
def Paid (a : S.Answer) (items : PacketRequest m n k b) : Option (Fin v) → Prop
  | some x => ((S.working a).controls.withItems items).Refines ((S.working a).member x)
  | none => True

/-- The demands of an old member contain the children which its truncations retain. The new scalar has the demands of a
plan at the angles of the answer, closed, which the controls of the answer extend later; the room of the answer fits
them, in the box of the scalar and in the named neighbourhoods.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,141–158`. -/
def Fitted (a : S.Answer) : Option (Fin v) → PacketRequest m n k b → Prop
  | some x, R => ∀ h : S.On a {x}, CutsClosed (S.cuts a x h) R
  | none, R => ClosedDemands Z.core R ∧
      (∃ R₀, R = (own.plan R₀).lowerAngles (S.working a).controls.maximumJoinEpsilon
        (S.working a).controls.maximumJoinEpsilon_positive) ∧
      LaterRequestExtension R ((S.working a).controls.withItems R) ∧
      FitsAll Z.core (S.working a).controls.ordinary R ∧ closure (S.working a).controls.ordinary.larger ⊆ own.box ∧
      RoomInRequirements ((S.working a).controls.withItems R)

/-- The truncations of a member of the longer list: those of the answer for an old member, the canonical ones of its
closed demands for the new scalar. -/
def memberCuts (a : S.Answer) (R : PacketRequest m n k b) : ∀ q : Option (Fin v),
    (∀ x, q = some x → S.On a {x}) → Paid S a R q → own.Fitted S a q R →
      WorkingCuts (extendedList Y Z q).core ((S.working a).controls.withItems R)
  | some x, single, paid, fitted => (fitted (single x rfl)).cuts (fun t h => paid.2.2.2.2.2.2.1 t h)
  | none, _, _, fitted => fitted.1.cuts (O := (S.working a).controls)

/-- The truncations of a member of the longer list keep the children of the canonical ones. -/
theorem memberCuts_canonical (a : S.Answer) (R : PacketRequest m n k b) : ∀ (q : Option (Fin v))
    (single : ∀ x, q = some x → S.On a {x}) (paid : Paid S a R q) (fitted : own.Fitted S a q R) t ht,
    ((own.memberCuts S a R q single paid fitted).truncation t ht).terms =
      (sourcePrefixTruncation (extendedList Y Z q).core.tree t.sign t.band t.prefixValues t.budget).terms
  | some x, single, _, _, t, _ => S.cuts_canonical a x (single x rfl) t _
  | none, _, _, _, _, _ => rfl

end OwnPlanRequests

section Lowered

variable {P O Q X : PacketRequest m n k b}

/-- Later requests compose. -/
theorem laterExtension_trans (first : LaterRequestExtension P O) (second : LaterRequestExtension O Q) :
    LaterRequestExtension P Q := by
  refine ⟨first.1.trans second.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact le_trans (first.2.1 j hj) (second.2.1 j (first.1.2.1 hj))
  · intro p hp
    exact second.2.2.1 p (first.2.2.1 p hp)
  · exact le_trans second.2.2.2.1 first.2.2.2.1
  · exact le_trans first.2.2.2.2.1 second.2.2.2.2.1
  · intro r hr hrP j hj l hlj
    by_cases hrO : r ∈ O.normalizations
    · exact first.2.2.2.2.2.1 r hrO hrP j hj l hlj
    · exact second.2.2.2.2.2.1 r hr hrO j (first.1.2.1 hj) l hlj
  · intro t ht hj
    exact first.2.2.2.2.2.2 t (second.2.2.2.2.2.2 t ht (first.1.2.1 hj)) hj

/-- Controls which pay the controls of a member pay its common controls. -/
theorem PaysControls.ofItems (h : PaysControls P (O.withItems X)) : PaysControls P O :=
  ⟨⟨h.controls.joins, h.controls.side, h.controls.angle, h.controls.jet, h.controls.taylor, h.controls.backstep,
    h.controls.smaller, h.controls.larger⟩, h.buffers, h.safe, h.collar⟩

/-- A request read at the angles of controls which pay it is extended later by these controls at its demands. -/
theorem later_lowered (h : PaysControls P O) :
    LaterRequestExtension (P.lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive)
      (O.withItems (P.lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive)) :=
  later_iff.mpr ⟨⟨⟨⟨h.controls.joins, h.controls.side, fun j => le_min (h.controls.angle j) le_rfl, h.controls.jet,
    h.controls.taylor, h.controls.backstep, h.controls.smaller, h.controls.larger⟩, h.buffers, h.safe, h.collar⟩,
    fun _ _ => min_le_right _ _⟩,
    ⟨⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩, fun _ h fresh => (fresh h).elim,
      fun _ h _ => h⟩⟩

/-- Closed demands at lower angles are closed. -/
theorem ClosedDemands.lowerAngles {K : PacketCore Tag F n b} (closed : ClosedDemands K P) (c : Fin m → ℝ)
    (positive : ∀ j, 0 < c j) : ClosedDemands K (P.lowerAngles c positive) :=
  ⟨closed.uses, closed.labels⟩

end Lowered

namespace OwnPlanRequests

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (own : OwnPlanRequests Z) (S : ListAnswers V Y G)

/-- Every finite request is answered by common demands of the longer list over an answer of the old list. The old list
is asked at the plan of the scalar of the closed demands on a room which fits them in its box; the demands are closed for
every member, and the new scalar has its plan at the angles of the answer, which the controls of the answer extend.
Source: `03-separation.tex:91–112,132–172`; `04-calculus.tex:34–77,95–158,223–241`. -/
theorem initialAnswer (c₀ : Fin v) (R : PacketRequest m n k b) :
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ Rw : PacketRequest m n k b, R.SameItems Rw →
      ∃ room : Set (ComplexSpace n), IsOpen room ∧ complexify b ∈ room ∧
      ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
      ∃ (a : S.Answer) (J : PacketRequest m n k b), S.On a univ ∧
        (∀ q, Paid S a J q ∧ own.Fitted S a q J) ∧
        LaterRequestExtension R' ((S.working a).controls.withItems J) ∧
        (S.working a).controls.retainedJoins = R'.retainedJoins ∧ room ⊆ (S.working a).controls.ordinary.larger ∧
        (S.working a).controls.jetOrder ≤ bound ∧ (S.working a).controls.taylorOrder ≤ bound ∧
        W₀.SameBeforeCeiling ((S.working a).controls.withItems J) := by
  let close := closeDemands fun x => (Y x).core
  obtain ⟨ρ₁, ρ₁small, ρ₁box, -⟩ := R.ordinary.bounded_refinement_within own.box own.box_open own.box_germ
  obtain ⟨ρ₂, ρ₂small, -, -⟩ := ρ₁.bounded_refinement_within univ isOpen_univ (mem_univ _)
  obtain ⟨σ, smaller, larger, fit⟩ := exists_fittingRoom Z.core (own.plan (close R)) ρ₂
  have wide (r : OrdinaryRoom n b) : r.smaller ⊆ r.larger := fun _ h => r.closure_inside (subset_closure h)
  have closedBox : closure σ.larger ⊆ own.box :=
    (closure_mono (larger.trans ρ₂small)).trans (ρ₁.closure_inside.trans ρ₁box)
  have σsmall : σ.smaller ⊆ R.ordinary.smaller :=
    (wide σ).trans (larger.trans (ρ₂small.trans ((wide ρ₁).trans ρ₁small)))
  have σlarge : σ.larger ⊆ R.ordinary.larger :=
    larger.trans (ρ₂small.trans ((wide ρ₁).trans (ρ₁small.trans (wide _))))
  obtain ⟨ceiling, positive, serveAll⟩ := S.initial (own.plan ((close R).withRoom σ))
  refine ⟨ceiling, positive, fun Rw alikeW => ?_⟩
  have alikeW₀ : (own.plan ((close R).withRoom σ)).SameItems (own.plan ((close Rw).withRoom σ)) :=
    own.plan_items ((closeDemands_items _ alikeW).withRoom σ)
  obtain ⟨room, opened, center, bound, W₀, serve⟩ := serveAll (own.plan ((close Rw).withRoom σ)) alikeW₀
  refine ⟨room, opened, center, bound, W₀.withItems (own.plan ((close Rw).withRoom σ)), fun R' words below => ?_⟩
  have alike : R.SameItems R' := alikeW.trans words.sameItems
  let R₁ := (close R').withRoom σ
  have alikeJ : (own.plan (close R)).SameListItems (own.plan R₁) := by
    have h := closeDemands_items (fun x => (Y x).core) alike
    exact own.plan_listItems ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations,
      h.ordinaryDomainRequirements⟩
  have laterClose : LaterRequestExtension R' (close R') :=
    later_iff.mpr ⟨⟨⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl⟩,
      fun _ h => h, le_rfl, le_rfl⟩, fun _ _ => le_rfl⟩,
      ⟨demands_closeDemands (fun x => (Y x).core) R', fun _ h fresh => (fresh h).elim, fun _ h _ => h⟩⟩
  have laterR₁ : LaterRequestExtension R' R₁ := by
    refine laterExtension_trans laterClose (later_withRoom (close R') ?_ ?_)
    · show σ.smaller ⊆ R'.ordinary.smaller
      rw [alike.ordinary]
      exact σsmall
    · show σ.larger ⊆ R'.ordinary.larger
      rw [alike.ordinary]
      exact σlarge
  have laterP : LaterRequestExtension R₁ (own.plan R₁) := own.plan_later R₁
  have joinsP : (own.plan R₁).retainedJoins = R'.retainedJoins := own.plan_joins R₁
  obtain ⟨a, W, on, same, later, joins, wideRoom, jet, taylor, agree⟩ :=
    serve (own.plan R₁) (own.plan_before ((closeDemands_before _ words).withRoom σ)) fun j held =>
      ((refines_iff.mp laterP.1).1.angle j).trans (below j (joinsP ▸ held))
  let O := (S.working a).controls
  let J := (own.plan R₁).lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive
  have asks (x : Fin v) : PaysFiniteRequest (own.plan R₁) ((S.working a).member x) :=
    (same x).symm ▸ pays_of_later later
  have inside (x : Fin v) := refines_iff.mp (asks x).refines
  have demands (x : Fin v) : DemandsIn J ((S.working a).items x) := by
    have d := demands_of_member (inside x).2
    exact ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩
  have children (x : Fin v) : HasChildren (Y x).core J := by
    have h := (closeDemands_closed (fun x => (Y x).core) R' σ x).children.mono (R' := own.plan R₁)
      (fun t ht => own.plan_transitions R₁ t ht) (refines_iff.mp laterP.1).2.uses
    exact ⟨h.main, h.background⟩
  have controlsJ : ControlsIn (O.withItems J) O :=
    ⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl⟩
  have floors := (inside c₀).1
  have roomP : (own.plan R₁).ordinary.larger ⊆ σ.larger := (refines_iff.mp laterP.1).1.larger
  have laterJ : LaterRequestExtension J (O.withItems J) :=
    later_lowered (PaysControls.ofItems (O := O) (X := (S.working a).items c₀) (pays_iff.mp (asks c₀)).1)
  have laterR : LaterRequestExtension R' (O.withItems J) := by
    have up : LaterRequestExtension (own.plan R₁) (O.withItems J) := by
      refine laterExtension_trans (O := J) (later_iff.mpr ⟨⟨⟨⟨subset_rfl, le_rfl, fun j => ?_, le_rfl, le_rfl, le_rfl,
        subset_rfl, subset_rfl⟩, fun _ h => h, le_rfl, le_rfl⟩, fun j held => ?_⟩,
        ⟨⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩,
          fun _ h fresh => (fresh h).elim, fun _ h _ => h⟩⟩) laterJ
      · exact min_le_left _ _
      · have top := later.2.1 j held
        rw [← same c₀] at top
        exact le_min le_rfl top
    exact laterExtension_trans laterR₁ (laterExtension_trans laterP up)
  refine ⟨a, J, on, ?_, laterR, (congrArg PacketRequest.retainedJoins (same c₀)).trans (joins.trans joinsP),
    wideRoom.trans (congrArg (fun W : PacketRequest m n k b => W.ordinary.larger) (same c₀)).ge,
    (congrArg PacketRequest.jetOrder (same c₀)).trans_le jet, (congrArg PacketRequest.taylorOrder (same c₀)).trans_le taylor,
    ?_⟩
  · rintro (_ | x)
    · refine ⟨trivial, (own.plan_closed R₁).lowerAngles _ _, ⟨R₁, rfl⟩, laterJ, ?_,
        (closure_mono (floors.larger.trans roomP)).trans closedBox, ?_⟩
      · exact fit.demands (closure_mono (floors.larger.trans roomP)) alikeJ.labels.subset
          (fun u h => alikeJ.domainUses ▸ h) fun t h => alikeJ.transitions ▸ h
      · exact fun U listed near => (S.fits a c₀ (S.on_subset a _ _ (subset_univ _) on)).2.2 U ((demands c₀).named U listed)
          near
    · have d := demands x
      exact ⟨refines_member controlsJ ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩,
        fun _ => (children x).cutsClosed _⟩
  · have old : W₀.SameBeforeCeiling ((S.working a).member c₀) := by
      rw [same c₀]
      exact agree
    have items : (own.plan ((close Rw).withRoom σ)).SameBeforeCeiling (own.plan R₁) :=
      own.plan_before ((closeDemands_before _ words).withRoom σ)
    exact ⟨items.labels, old.retainedJoins, items.domainUses, items.derivatives, items.transitions,
      items.normalizations, old.jetOrder, old.taylorOrder, old.angularBufferPowers, old.safeIntervalLength,
      old.collarWindowConstant, old.ordinary, items.ordinaryDomainRequirements⟩

end OwnPlanRequests

namespace OwnPlanRequests

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (own : OwnPlanRequests Z) (S : ListAnswers V Y G)

/-- The members of a part of the longer list which read an old member: the old member itself. -/
def readersOf (place : Fin w → Option (Fin v)) (P : Set (Fin w)) (x : Fin v) : List (Fin w) :=
  (List.finRange w).filter fun e => @decide (e ∈ P ∧ place e = some x) (Classical.propDecidable _)

/-- The demands of a member in the later answer: the new scalar has its plan on the later room at the angles of the
answer, and an old member has all uses of its demands in the later answer of the old list, at its own transitions. -/
def answered (W : ListRequest m n k v b) (σ : OrdinaryRoom n b) :
    Option (Fin v) → PacketRequest m n k b → PacketRequest m n k b
  | some x, R => { W.items x with
      transitions := R.transitions
      normalizations := R.normalizations
      ordinaryDomainRequirements := R.ordinaryDomainRequirements }
  | none, R => (own.plan (R.withRoom σ)).lowerAngles W.controls.maximumJoinEpsilon W.controls.maximumJoinEpsilon_positive

set_option maxHeartbeats 3200000 in
/-- A later request of the longer list has a later answer at the same selected joins: the old list answers the new
demands of its members and of the context at the controls of the plan of the new scalar on a room which fits its new
demands, and the new scalar has that plan at the angles of the answer. The room of the request is kept when it fits the
new demands of each member.
Source: `03-separation.tex:91–112,132–147,187–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,95–158,223–241,494–537`. -/
theorem laterAnswer (c₀ : Fin v) (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
    (a : S.Answer) (I : Fin w → PacketRequest m n k b) (P : Set (Fin w)) (R : ListRequest m n k w b) (some : P.Nonempty)
    (on : S.On a (reads c₀ place P)) (paid : ∀ e ∈ P, Paid S a (I e) (place e))
    (fitted : ∀ e ∈ P, own.Fitted S a (place e) (I e))
    (extension : ∀ e ∈ P, LaterRequestExtension ((S.working a).controls.withItems (I e)) (R.member e))
    (good : S.Answer → Prop)
    (serve : ∀ asks : ListRequest m n k v b,
      (∀ x, asks.items x = gatherDemands ((S.working a).items x) (fun e => R.member e) (readersOf place P x)) →
      asks.controls.retainedJoins = R.controls.retainedJoins →
      asks.controls.jetOrder = R.controls.jetOrder → asks.controls.taylorOrder = R.controls.taylorOrder →
      (∀ x ∈ reads c₀ place P, LaterRequestExtension ((S.working a).member x) (asks.member x)) →
      ∃ a', S.On a' (reads c₀ place P) ∧
        (∀ x ∈ reads c₀ place P, PaysFiniteRequest (asks.member x) ((S.working a').member x) ∧
          LaterRequestExtension ((S.working a).member x) ((S.working a').member x)) ∧
        (S.working a').controls.retainedJoins = asks.controls.retainedJoins ∧
        ((∀ x ∈ reads c₀ place P,
            OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom asks.controls.ordinary) (asks.member x)) →
          asks.controls.ordinary.larger ⊆ (S.working a').controls.ordinary.larger ∧
          ∀ x ∈ reads c₀ place P,
            OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom asks.controls.ordinary)
              ((S.working a').member x)) ∧
        good a') :
    ∃ (a' : S.Answer) (I' : Fin w → PacketRequest m n k b), S.On a' (reads c₀ place P) ∧
      (∀ e ∈ P, Paid S a' (I' e) (place e) ∧ own.Fitted S a' (place e) (I' e)) ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((S.working a').controls.withItems (I' e)) ∧
        LaterRequestExtension ((S.working a).controls.withItems (I e)) ((S.working a').controls.withItems (I' e))) ∧
      (S.working a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core
          (((S.working a).controls.withItems (I e)).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (S.working a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core
          (((S.working a).controls.withItems (I e)).withRoom R.controls.ordinary)
          ((S.working a').controls.withItems (I' e))) ∧ good a' := by
  classical
  let O := (S.working a).controls
  let ρ := R.controls.ordinary
  obtain ⟨e₁, he₁⟩ := some
  have controls : LaterControls O R.controls := (later_withItems.mp (extension e₁ he₁)).1
  have demandsR (e : Fin w) (he : e ∈ P) : LaterDemands O.retainedJoins (I e) (R.member e) := by
    have h := (later_withItems.mp (extension e he)).2
    exact ⟨⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩, h.new_normalizations, h.joined⟩
  have paidOld (e : Fin w) (he : e ∈ P) (x : Fin v) (h : place e = Option.some x) :
      (O.withItems (I e)).Refines ((S.working a).member x) := by
    have h' := paid e he
    rw [h] at h'
    exact h'
  have closed (e : Fin w) (he : e ∈ P) (h : place e = none) := by
    have h' := fitted e he
    rw [h] at h'
    exact h'
  -- the plan of the new scalar under the later request
  have planOf (e : Fin w) (he : e ∈ P) (h : place e = none) (σ : OrdinaryRoom n b) (inner : σ.smaller ⊆ ρ.smaller)
      (outer : σ.larger ⊆ ρ.larger) : ∃ R₀ : PacketRequest m n k b,
      LaterRequestExtension ((own.plan R₀).lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive)
        ((R.member e).withRoom σ) ∧ σ.larger ⊆ (own.plan R₀).ordinary.larger ∧
      I e = (own.plan R₀).lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive := by
    obtain ⟨R₀, hR₀⟩ := (closed e he h).2.1
    have later := (closed e he h).2.2.1
    have room : σ.larger ⊆ (I e).ordinary.larger :=
      outer.trans (controls.controls.larger.trans (refines_iff.mp later.1).1.larger)
    have next : LaterRequestExtension (O.withItems (I e)) ((R.member e).withRoom σ) :=
      laterExtension_trans (extension e he) (later_withRoom (R.member e) inner outer)
    rw [hR₀] at later room next
    exact ⟨R₀, laterExtension_trans later next, room, hR₀⟩
  have keepsFits (e : Fin w) (he : e ∈ P) (h : place e = none) (σ : OrdinaryRoom n b) (inner : σ.smaller ⊆ ρ.smaller)
      (outer : σ.larger ⊆ ρ.larger) (fit : OrdinaryRoomFits Z.core ((I e).withRoom σ) ((R.member e).withRoom σ)) :
      (own.plan ((R.member e).withRoom σ)).ordinary = σ ∧
        OrdinaryRoomFits Z.core ((I e).withRoom σ) (own.plan ((R.member e).withRoom σ)) := by
    obtain ⟨R₀, later, room, hR₀⟩ := planOf e he h σ inner outer
    rw [hR₀] at fit
    have base : OrdinaryRoomFits Z.core ((own.plan R₀).withRoom σ) ((R.member e).withRoom σ) :=
      fits_base fit ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl
    refine ⟨own.plan_keeps R₀ _ _ _ later room base, ?_⟩
    rw [hR₀]
    exact fits_base (own.plan_fits R₀ _ _ _ later room base)
      ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl
  -- the room of the later answer
  let Fits : Prop := ∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core ((O.withItems (I e)).withRoom ρ)
    (R.member e)
  have zedFits (fits : Fits) (e : Fin w) (he : e ∈ P) (h : place e = none) :
      OrdinaryRoomFits Z.core ((I e).withRoom ρ) ((R.member e).withRoom ρ) := by
    have h' := fits e he
    rw [h] at h'
    exact fits_demands (fits_base h' ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
      subset_rfl) ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
  obtain ⟨σ, inner, outer, prepared, keepRoom⟩ : ∃ σ : OrdinaryRoom n b, σ.smaller ⊆ ρ.smaller ∧ σ.larger ⊆ ρ.larger ∧
      (∀ e ∈ P, place e = none → FitsAll Z.core σ (own.plan ((R.member e).withRoom σ)) ∧
        ∀ U ∈ (R.member e).ordinaryDomainRequirements, U ∈ nhds (complexify b) → closure σ.larger ⊆ U) ∧
      (Fits → σ = ρ ∧ ∀ e ∈ P, place e = none → (own.plan ((R.member e).withRoom σ)).ordinary = σ ∧
        OrdinaryRoomFits Z.core ((I e).withRoom σ) (own.plan ((R.member e).withRoom σ))) := by
    by_cases fits : Fits
    · refine ⟨ρ, subset_rfl, subset_rfl, fun e he h => ⟨?_, fun U listed near => ?_⟩,
        fun _ => ⟨rfl, fun e he h => keepsFits e he h ρ subset_rfl subset_rfl (zedFits fits e he h)⟩⟩
      · exact ((closed e he h).2.2.2.1.demands (closure_mono controls.controls.larger) subset_rfl
          (fun _ h => h) fun _ h => h).union (keepsFits e he h ρ subset_rfl subset_rfl (zedFits fits e he h)).2
      · by_cases old : U ∈ (I e).ordinaryDomainRequirements
        · exact (closure_mono controls.controls.larger).trans ((closed e he h).2.2.2.2.2 U old near)
        · have h' := fits e he
          rw [h] at h'
          exact h'.2.1 U listed old
    · by_cases last : ∃ e, e ∈ P ∧ place e = none
      · obtain ⟨e₀, inP, h₀⟩ := last
        let named : Set (Set (ComplexSpace n)) :=
          {U | U ∈ (R.member e₀).ordinaryDomainRequirements ∧ U ∈ nhds (complexify b)}
        have finite : named.Finite :=
          (R.member e₀).ordinaryDomainRequirements.finite_toSet.subset fun U h => h.1
        obtain ⟨σ, small, large, extra, fit⟩ := exists_fitRoom Z.core (own.plan (R.member e₀)) ρ named finite
          fun U h => h.2
        refine ⟨σ, small, large, fun e _ h => ?_, fun h => (fits h).elim⟩
        obtain rfl : e = e₀ := injective (h.trans h₀.symm)
        have same : (own.plan (R.member e)).SameListItems (own.plan ((R.member e).withRoom σ)) :=
          own.plan_listItems ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨FitsAll.demands (ordinaryRoomFits_empty fit) subset_rfl same.labels.subset
          (fun u h => same.domainUses ▸ h) (fun t h => same.transitions ▸ h), fun U listed near => extra U ⟨listed, near⟩⟩
      · exact ⟨ρ, subset_rfl, subset_rfl, fun e he h => (last ⟨e, he, h⟩).elim, fun h => (fits h).elim⟩
  -- the controls at which the old list is asked
  obtain ⟨T, toT, ceilingsT, joinsT, jetT, taylorT, roomT, keptT, zedT⟩ : ∃ T : PacketRequest m n k b,
      PaysControls R.controls T ∧
      (∀ j ∈ R.controls.retainedJoins, R.controls.maximumJoinEpsilon j ≤ T.maximumJoinEpsilon j) ∧
      T.retainedJoins = R.controls.retainedJoins ∧ T.jetOrder = R.controls.jetOrder ∧
      T.taylorOrder = R.controls.taylorOrder ∧ T.ordinary.larger ⊆ σ.larger ∧ (Fits → T.ordinary = ρ) ∧
      ∀ e ∈ P, place e = none → T = own.plan ((R.member e).withRoom σ) := by
    by_cases hZ : ∃ e, e ∈ P ∧ place e = none
    · obtain ⟨eZ, inZ, atZ⟩ := hZ
      have laterP := own.plan_later ((R.member eZ).withRoom σ)
      have c := (refines_iff.mp laterP.1).1
      have floors : own.jetFloor ≤ R.controls.jetOrder ∧ own.taylorFloor ≤ R.controls.taylorOrder := by
        obtain ⟨R₀, hR₀⟩ := (closed eZ inZ atZ).2.1
        have up := (refines_iff.mp (closed eZ inZ atZ).2.2.1.1).1
        have floor := own.plan_floor R₀
        rw [hR₀] at up
        exact ⟨floor.1.trans (up.jet.trans controls.controls.jet),
          floor.2.trans (up.taylor.trans controls.controls.taylor)⟩
      refine ⟨own.plan ((R.member eZ).withRoom σ),
        (⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, inner, outer⟩, fun _ h => h, le_rfl, le_rfl⟩ :
          PaysControls R.controls ((R.member eZ).withRoom σ)).trans (pays_iff.mp (pays_of_later laterP)).1,
        fun j held => laterP.2.1 j held, own.plan_joins _,
        le_antisymm ((own.plan_orders _).1.trans (max_le le_rfl floors.1)) c.jet,
        le_antisymm ((own.plan_orders _).2.trans (max_le le_rfl floors.2)) c.taylor, c.larger,
        fun fits => ((keepRoom fits).2 eZ inZ atZ).1.trans (keepRoom fits).1, fun e _ h => ?_⟩
      rw [injective (h.trans atZ.symm)]
    · exact ⟨R.controls.withRoom σ, ⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, inner, outer⟩,
        fun _ h => h, le_rfl, le_rfl⟩, fun _ _ => le_rfl, rfl, rfl, rfl, subset_rfl, fun fits => (keepRoom fits).1,
        fun e he h => (hZ ⟨e, he, h⟩).elim⟩
  have laterT : LaterControls O T :=
    ⟨controls.toPaysControls.trans toT,
      fun j held => (controls.ceilings j held).trans (ceilingsT j (controls.controls.joins held))⟩
  let readers (x : Fin v) : List (Fin w) := readersOf place P x
  have reader {x : Fin v} {e : Fin w} : e ∈ readers x ↔ e ∈ P ∧ place e = Option.some x := by
    simp only [readers, readersOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  let asks : ListRequest m n k v b := ⟨T, fun x => gatherDemands ((S.working a).items x) (fun e => R.member e) (readers x)⟩
  have gathered (x : Fin v) : LaterDemands O.retainedJoins ((S.working a).items x) (asks.items x) := by
    refine gatherDemands_later (fun e => R.member e) (readers x) fun e he => ?_
    obtain ⟨inP, at_x⟩ := reader.mp he
    have inside := (refines_iff.mp (paidOld e inP x at_x)).2
    have later := demandsR e inP
    exact ⟨fun r h fresh => later.new_normalizations r h fun old => fresh (inside.normalizations old),
      fun t h held => inside.transitions t (later.joined t h held)⟩
  obtain ⟨a', on', each, joins', kept, goodA⟩ := serve asks (fun _ => rfl) joinsT jetT taylorT
    fun x _ => later_withItems.mpr ⟨laterT, gathered x⟩
  let O' := (S.working a').controls
  have context : c₀ ∈ reads c₀ place P := Or.inl rfl
  have paidT : PaysControls T O' := (pays_iff.mp (each c₀ context).1).1.of_withItems
  have laterO : LaterControls O O' := (later_withItems.mp (each c₀ context).2).1
  have ownNew (e : Fin w) (he : e ∈ P) (x : Fin v) (h : place e = Option.some x) :
      DemandsIn (R.member e) ((S.working a').items x) := by
    have here : x ∈ reads c₀ place P := Or.inr ⟨e, he, h⟩
    exact (gatherDemands_contains (fun e => R.member e) (readers x) (reader.mpr ⟨he, h⟩)).trans
      (demands_withItems.mp (pays_iff.mp (each x here).1).2)
  -- the demands of the longer list
  let I' (e : Fin w) := own.answered (S.working a') σ (place e) (R.member e)
  have zedPlan (e : Fin w) (h : place e = none) :
      I' e = (own.plan ((R.member e).withRoom σ)).lowerAngles O'.maximumJoinEpsilon O'.maximumJoinEpsilon_positive := by
    change own.answered (S.working a') σ (place e) (R.member e) = _
    rw [h]
    rfl
  have oldPlan (e : Fin w) (x : Fin v) (h : place e = Option.some x) :
      I' e = { (S.working a').items x with
        transitions := (R.member e).transitions
        normalizations := (R.member e).normalizations
        ordinaryDomainRequirements := (R.member e).ordinaryDomainRequirements } := by
    change own.answered (S.working a') σ (place e) (R.member e) = _
    rw [h]
    rfl
  have contains (e : Fin w) (he : e ∈ P) : DemandsIn (R.member e) (I' e) := by
    rcases h : place e with _ | x
    · rw [zedPlan e h]
      have d := (refines_iff.mp (own.plan_later ((R.member e).withRoom σ)).1).2
      exact ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩
    · rw [oldPlan e x h]
      have h' := ownNew e he x h
      exact ⟨h'.labels, h'.words, h'.uses, fun _ h => h, subset_rfl, fun _ h => h⟩
  have laterItems (e : Fin w) (he : e ∈ P) : LaterDemands O.retainedJoins (I e) (I' e) := by
    refine ⟨(demandsR e he).toDemandsIn.trans (contains e he), fun r present fresh => ?_, fun t present held => ?_⟩
    · rcases h : place e with _ | x
      · rw [zedPlan e h] at present
        by_cases old : r ∈ (R.member e).normalizations
        · exact (demandsR e he).new_normalizations r old fresh
        · exact fun j held l le => (own.plan_later ((R.member e).withRoom σ)).2.2.2.2.2.1 r present old j
            (controls.controls.joins held) l le
      · rw [oldPlan e x h] at present
        exact (demandsR e he).new_normalizations r present fresh
    · rcases h : place e with _ | x
      · rw [zedPlan e h] at present
        exact (demandsR e he).joined t (own.plan_transitions ((R.member e).withRoom σ) t present) held
      · rw [oldPlan e x h] at present
        exact (demandsR e he).joined t present held
  have ownAnswer (e : Fin w) (he : e ∈ P) : Paid S a' (I' e) (place e) ∧ own.Fitted S a' (place e) (I' e) := by
    rcases h : place e with _ | x
    · rw [zedPlan e h]
      obtain ⟨fit, named⟩ := prepared e he h
      have narrow : O'.ordinary.larger ⊆ σ.larger := paidT.controls.larger.trans roomT
      have pays : PaysControls (own.plan ((R.member e).withRoom σ)) O' := by
        rw [← zedT e he h]
        exact paidT
      refine ⟨trivial, (own.plan_closed _).lowerAngles _ _, ⟨(R.member e).withRoom σ, rfl⟩, later_lowered pays,
        FitsAll.demands fit (closure_mono narrow) subset_rfl (fun _ h => h) fun _ h => h, ?_, fun U listed near => ?_⟩
      · exact (closure_mono (narrow.trans (outer.trans controls.controls.larger))).trans (closed e he h).2.2.2.2.1
      · have listed' : U ∈ (R.member e).ordinaryDomainRequirements := by
          have same := own.plan_named ((R.member e).withRoom σ)
          change U ∈ (own.plan ((R.member e).withRoom σ)).ordinaryDomainRequirements at listed
          rw [same] at listed
          exact listed
        exact (closure_mono narrow).trans (named U listed' near)
    · rw [oldPlan e x h]
      have h' := ownNew e he x h
      exact ⟨DemandsIn.refines ⟨subset_rfl, subset_rfl, fun _ h => h, h'.transitions, h'.normalizations, h'.named⟩,
        fun single => cutsClosed_of_uses (S.cuts a' x single) fun _ h => h⟩
  refine ⟨a', I', on', ownAnswer, fun e he => ⟨pays_iff.mpr ⟨(toT.trans paidT).withItems, ?_⟩,
    later_withItems.mpr ⟨laterO, laterItems e he⟩⟩, joins'.trans joinsT, fun fits => ?_, goodA⟩
  · have h := contains e he
    exact ⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩
  · obtain ⟨rfl, keptPlan⟩ := keepRoom fits
    have roomAsk : asks.controls.ordinary = ρ := keptT fits
    have fitsAsked : ∀ x ∈ reads c₀ place P,
        OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom asks.controls.ordinary) (asks.member x) := by
      intro x _
      rw [roomAsk]
      have base : OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom ρ) (asks.items x) := by
        refine gatherDemands_fits (fun e => R.member e) (readers x) ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h,
          subset_rfl, fun _ h => h⟩ fun e he => ?_
        obtain ⟨inP, at_x⟩ := reader.mp he
        have inside := (refines_iff.mp (paidOld e inP x at_x)).2
        have wider : DemandsIn ((O.withItems (I e)).withRoom ρ) (((S.working a).member x).withRoom ρ) :=
          ⟨inside.labels, inside.words, inside.uses, inside.transitions, inside.normalizations, inside.named⟩
        have h' := fits e inP
        rw [at_x] at h'
        exact fits_base h' wider subset_rfl
      exact fits_demands base ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
    obtain ⟨keptRoom, _⟩ := kept fitsAsked
    rw [roomAsk] at keptRoom
    refine ⟨keptRoom, fun e he => ?_⟩
    have result : OrdinaryRoomFits (extendedList Y Z (place e)).core ((O.withItems (I e)).withRoom ρ) (I' e) := by
      rcases h : place e with _ | x
      · rw [zedPlan e h]
        exact fits_demands (fits_base (keptPlan e he h).2
          ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl)
          ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
      · rw [oldPlan e x h]
        have single : S.On a' {x} := S.on_subset a' _ _ (singleton_subset_iff.mpr (Or.inr ⟨e, he, h⟩)) on'
        have h' := fits e he
        rw [h] at h'
        have small := ownNew e he x h
        have all : FitsAll (Y x).core ρ (own.answered (S.working a') ρ (Option.some x) (R.member e)) :=
          FitsAll.demands (S := (S.working a').member x) (S.fits a' x single).1 (closure_mono keptRoom) subset_rfl
            (fun _ h => h) small.transitions
        exact all.over h'.2.1
    exact fits_demands result ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩

end OwnPlanRequests

/-! ### Seeds of the occurrences -/

section Seeds

variable {Y : Fin v → FrameAtom C} {Z : FrameAtom C} {R₀ : PacketRequest m n k b} {T : PacketTest F n b R₀}

/-- The seed of an occurrence of an old member, or a given seed of an old member at an occurrence of the scalar. -/
def oldFlag (x₀ : Fin v) : ∀ q : Option (Fin v), PacketFlagEvaluation (extendedList Y Z q).core T →
    PacketFlagEvaluation (Y x₀).core T → PacketFlagEvaluation (Y (q.getD x₀)).core T
  | some _, E, _ => E
  | none, _, E₁ => E₁

/-- The seed of an occurrence of an old member. -/
def oldSeed (x₀ : Fin v) : ∀ q : Option (Fin v), q.isSome = true →
    PacketFlagEvaluation (extendedList Y Z q).core T → PacketFlagEvaluation (Y (q.getD x₀)).core T
  | some _, _, E => E
  | none, h, _ => absurd h (by simp)

/-- The seed of an occurrence of the scalar, or a given seed of the scalar at an occurrence of an old member. -/
def zedFlag : ∀ q : Option (Fin v), PacketFlagEvaluation (extendedList Y Z q).core T →
    PacketFlagEvaluation Z.core T → PacketFlagEvaluation Z.core T
  | none, E, _ => E
  | some _, _, E₀ => E₀

/-- The seed of an occurrence of the scalar. -/
def zedSeed : ∀ q : Option (Fin v), q = none → PacketFlagEvaluation (extendedList Y Z q).core T →
    PacketFlagEvaluation Z.core T
  | none, _, E => E
  | some _, h, _ => absurd h (by simp)

theorem oldFlag_eq (x₀ : Fin v) : ∀ (q : Option (Fin v)) (h : q.isSome = true)
    (E : PacketFlagEvaluation (extendedList Y Z q).core T) (E₁ : PacketFlagEvaluation (Y x₀).core T),
    oldFlag x₀ q E E₁ = oldSeed x₀ q h E
  | some _, _, _, _ => rfl
  | none, h, _, _ => absurd h (by simp)

theorem zedFlag_eq : ∀ (q : Option (Fin v)) (h : q = none) (E : PacketFlagEvaluation (extendedList Y Z q).core T)
    (E₀ : PacketFlagEvaluation Z.core T), zedFlag q E E₀ = zedSeed q h E
  | none, _, _, _ => rfl
  | some _, h, _, _ => absurd h (by simp)

theorem oldFlag_lift (x₀ : Fin v) {ℓ : Bool → Fin m → Tag} : ∀ (q : Option (Fin v))
    (E : PacketFlagEvaluation (extendedList Y Z q).core T) (E₁ : PacketFlagEvaluation (Y x₀).core T),
    E.lift = ℓ → E₁.lift = ℓ → (oldFlag x₀ q E E₁).lift = ℓ
  | some _, _, _, h, _ => h
  | none, _, _, _, h => h

theorem oldSeed_lift (x₀ : Fin v) : ∀ (q : Option (Fin v)) (h : q.isSome = true)
    (E : PacketFlagEvaluation (extendedList Y Z q).core T), (oldSeed x₀ q h E).lift = E.lift
  | some _, _, _ => rfl
  | none, h, _ => absurd h (by simp)

theorem zedFlag_lift {ℓ : Bool → Fin m → Tag} : ∀ (q : Option (Fin v))
    (E : PacketFlagEvaluation (extendedList Y Z q).core T) (E₀ : PacketFlagEvaluation Z.core T),
    E.lift = ℓ → E₀.lift = ℓ → (zedFlag q E E₀).lift = ℓ
  | none, _, _, h, _ => h
  | some _, _, _, _, h => h

theorem zedFlag_agree {R₁ : PacketRequest m n k b} {T₁ : PacketTest F n b R₁} : ∀ (q : Option (Fin v))
    (h : q = none) (E : PacketFlagEvaluation (extendedList Y Z q).core T) (E₀ : PacketFlagEvaluation Z.core T)
    (X : PacketEvaluation Z.core T₁), CutoffSeedAgreement X (zedFlag q E E₀) → CutoffSeedAgreement X (zedSeed q h E)
  | none, _, _, _, _, agree => agree
  | some _, h, _, _, _, _ => absurd h (by simp)

theorem zedSeed_lift : ∀ (q : Option (Fin v)) (h : q = none) (E : PacketFlagEvaluation (extendedList Y Z q).core T),
    (zedSeed q h E).lift = E.lift
  | none, _, _ => rfl
  | some _, h, _ => absurd h (by simp)

end Seeds

/-- The joint estimates of an empty list. -/
def OwnEstimates.empty (W : ListRequest m n k 0 b) (A : ControlledPacketTests F b W.controls ι)
    (L : Fin 0 → FrameAtom C) : OwnEstimates W A L where
  evaluation e := e.elim0
  bounds e := e.elim0
  threshold := ⟨[]⟩
  threshold_expressions d hd := absurd hd (List.not_mem_nil)
  bounds_ready e := e.elim0
  bounds_rates e := e.elim0
  joinWeight := 0
  joinWeight_nonnegative := le_rfl
  join_room e := e.elim0
  own_losses e := e.elim0
  cross_losses _ _ := ⟨0, ⟨[]⟩, le_rfl, fun d hd => absurd hd (List.not_mem_nil), fun e => e.elim0⟩
  safe_columns _ a _ _ :=
    ⟨a, ⟨le_rfl, le_add_of_nonneg_right W.controls.safeIntervalLength_positive.le⟩, fun e => e.elim0⟩
  cutoff_sources e := e.elim0
  cutoff_control e := e.elim0

/-- The reply of a list whose members take their estimates from one estimated list on the family.
Source: `03-separation.tex:149–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
theorem replyOfMembersWithin {N : ℕ} {W : ListRequest m n k (N + 1) b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin (N + 1) → FrameAtom C} {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin (N + 1) → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) {width : ℝ}
    {u : ℕ} {items : Fin u → PacketRequest m n k b} {L' : Fin u → FrameAtom C}
    (B : OwnEstimates (⟨W.controls, items⟩ : ListRequest m n k u b) A L') (rates : CommonFar A A.threshold)
    (columns : ∃ far : RateThreshold m, CommonFar A far ∧ ∀ p i (u : ℝ), (A.test i).geometry.commonStart < u →
      ForwardTarget A far i u → GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - width) (u + width))
        (packetRealSourcePath (A.test i)) (Good (seed 0 i).lift) u →
      SafeColumn (B.evaluation p i) (B.bounds p).threshold (B.bounds p).constant u)
    (M : ∀ e, ListMember B B.threshold (L e) (W.items e) (G e))
    (lift : ∀ e i, ((M e).evaluation i).lift = (seed e i).lift)
    (agree : ∀ e i, CutoffSeedAgreement ((M e).evaluation i) (seed e i))
    (trunc : ∀ e t ht, ((M e).bounds.transition t ht).truncation = (cuts e).truncation t ht)
    (back : ∀ e l sign j t ht matchAt, ((M e).bounds.background_transition l sign j t ht matchAt).truncation =
      (cuts e).backgroundTruncation l sign j t ht matchAt) :
    ListReplyWithin W A L cuts seed G Good width := by
  have common : CommonFar A B.threshold := fun d hd => by
    obtain ⟨t, ht, same⟩ := B.threshold_expressions d hd
    exact same ▸ rates t ht
  obtain ⟨far, farRates, grows⟩ := columns
  refine ⟨listEstimates (B := B) common B.threshold_expressions (fun _ _ h => h) M rates, lift, agree, trunc, back,
    fun e => (M e).growth, ⟨far.comparisons ++ B.threshold.comparisons⟩, farRates.append common,
    fun i z target d hd => target.2.2 d (List.mem_append_right _ hd), fun e i u after target good => ?_⟩
  have before : ForwardTarget A far i u := ⟨target.1, target.2.1, fun d hd => target.2.2 d (List.mem_append_left _ hd)⟩
  refine (M e).column i u fun p => grows p i u after before ?_
  rw [lifts 0 e i]
  exact good

/-- The reply of a list whose members take their estimates from one estimated list on the family.
Source: `03-separation.tex:149–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
theorem replyOfMembers {N : ℕ} {W : ListRequest m n k (N + 1) b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin (N + 1) → FrameAtom C} {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin (N + 1) → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    {u : ℕ} {items : Fin u → PacketRequest m n k b} {L' : Fin u → FrameAtom C}
    (B : OwnEstimates (⟨W.controls, items⟩ : ListRequest m n k u b) A L') (rates : CommonFar A A.threshold)
    (columns : ∃ far : RateThreshold m, CommonFar A far ∧ ∀ p i (u : ℝ), (A.test i).geometry.commonStart < u →
      ForwardTarget A far i u → GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - W.controls.safeIntervalLength) (u + W.controls.safeIntervalLength))
        (packetRealSourcePath (A.test i)) (Good (seed 0 i).lift) u →
      SafeColumn (B.evaluation p i) (B.bounds p).threshold (B.bounds p).constant u)
    (M : ∀ e, ListMember B B.threshold (L e) (W.items e) (G e))
    (lift : ∀ e i, ((M e).evaluation i).lift = (seed e i).lift)
    (agree : ∀ e i, CutoffSeedAgreement ((M e).evaluation i) (seed e i))
    (trunc : ∀ e t ht, ((M e).bounds.transition t ht).truncation = (cuts e).truncation t ht)
    (back : ∀ e l sign j t ht matchAt, ((M e).bounds.background_transition l sign j t ht matchAt).truncation =
      (cuts e).backgroundTruncation l sign j t ht matchAt) :
    ListReply W A L cuts seed G Good :=
  replyOfMembersWithin lifts B rates columns M lift agree trunc back

namespace OwnPlanRequests

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (own : OwnPlanRequests Z) (S : ListAnswers V Y G)

/-- The truncations of a member of the longer list: those of the answer for an old member, the own ones for the new
scalar. -/
def Cuts (a : S.Answer) (items : PacketRequest m n k b) :
    ∀ q, WorkingCuts (extendedList Y Z q).core ((S.working a).controls.withItems items) → Prop
  | some x, c => ∀ h : S.On a {x}, (∀ t ht ht', c.truncation t ht = (S.cuts a x h).truncation t ht') ∧
      ∀ l sign j t ht ht' matchAt, c.backgroundTruncation l sign j t ht matchAt =
        (S.cuts a x h).backgroundTruncation l sign j t ht' matchAt
  | none, c => ∃ closed : ClosedDemands Z.core items, c = closed.cuts (O := (S.working a).controls)

theorem memberCuts_chosen (a : S.Answer) (R : PacketRequest m n k b) : ∀ (q : Option (Fin v))
    (single : ∀ x, q = some x → S.On a {x}) (paid : Paid S a R q) (fitted : own.Fitted S a q R),
    Cuts (Z := Z) S a R q (own.memberCuts S a R q single paid fitted)
  | some _, _, _, _ => fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  | none, _, _, fitted => ⟨fitted.1, rfl⟩

variable {own S}

set_option maxHeartbeats 1600000 in
/-- One occurrence of a member of the longer list in a list of estimates on its family: an old member, or the new
scalar, read at its place in the list at fewer demands.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–158,407–429`. -/
theorem occurrence (a : S.Answer) {A : ControlledPacketTests F b (S.working a).controls ι}
    {u : ℕ} {items : Fin u → PacketRequest m n k b} {L : Fin u → FrameAtom C}
    (B : OwnEstimates (⟨(S.working a).controls, items⟩ : ListRequest m n k u b) A L) (x₀ : Fin v)
    (J : PacketRequest m n k b) (q : Option (Fin v)) (R : PacketRequest m n k b) (paid : Paid S a R q)
    (single : ∀ x, q = some x → S.On a {x}) (atZ : q = none → R = J)
    (E : ∀ i, PacketFlagEvaluation (extendedList Y Z q).core ((A.withItems R).test i))
    (w : WorkingCuts (extendedList Y Z q).core ((S.working a).controls.withItems R)) (chosen : Cuts (Z := Z) S a R q w)
    (old : ∀ h : q.isSome = true, ∃ M : ListMember B B.threshold (Y (q.getD x₀)) ((S.working a).items (q.getD x₀))
      (G (q.getD x₀)), (∀ i, (M.evaluation i).lift = (E i).lift) ∧
      (∀ i, CutoffSeedAgreement (M.evaluation i) (oldSeed x₀ q h (E i))) ∧
      ∀ on : S.On a {q.getD x₀}, (∀ t ht, (M.bounds.transition t ht).truncation = (S.cuts a _ on).truncation t ht) ∧
        ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
          (S.cuts a _ on).backgroundTruncation l sign j t ht matchAt)
    (zed : ∀ h : q = none, ∃ M : ListMember B B.threshold Z J g, (∀ i, (M.evaluation i).lift = (E i).lift) ∧
      (∀ i, CutoffSeedAgreement (M.evaluation i) (zedSeed q h (E i))) ∧
      ∀ closed : ClosedDemands Z.core J, (∀ t ht, (M.bounds.transition t ht).truncation =
          (closed.cuts (O := (S.working a).controls)).truncation t ht) ∧
        ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
          (closed.cuts (O := (S.working a).controls)).backgroundTruncation l sign j t ht matchAt) :
    ∃ M : ListMember B B.threshold (extendedList Y Z q) R (extendedGrowth G g q),
      (∀ i, (M.evaluation i).lift = (E i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (E i)) ∧
      (∀ t ht, (M.bounds.transition t ht).truncation = w.truncation t ht) ∧
      ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
        w.backgroundTruncation l sign j t ht matchAt := by
  rcases q with _ | x
  · obtain rfl := atZ rfl
    obtain ⟨closed, rfl⟩ := chosen
    obtain ⟨M, lift, agree, cuts⟩ := zed rfl
    exact ⟨M, lift, agree, (cuts closed).1, (cuts closed).2⟩
  · obtain ⟨M₀, lift, agree, cuts⟩ := old rfl
    obtain ⟨M, read⟩ := M₀.restrict (S' := R) paid
    have keep : ∀ t ∈ R.transitions, t ∈ ((S.working a).items x).transitions := paid.2.2.2.2.2.2.1
    have on := single x rfl
    have trunc := chosen on
    refine ⟨M, fun i => (read.lift i).trans (lift i), fun i d word z here there => ?_,
      fun t ht => (read.transition t (keep t ht) ht).trans (((cuts on).1 t (keep t ht)).trans
        (trunc.1 t ht (keep t ht)).symm),
      fun l sign j t ht matchAt => (read.background l sign j t (keep t ht) ht matchAt).trans
        (((cuts on).2 l sign j t (keep t ht) matchAt).trans (trunc.2 l sign j t ht (keep t ht) matchAt).symm)⟩
    rw [read.cutoff i d word z]
    exact agree i d word z (read.cutoffDomain i d ▸ here) there

variable (S)

set_option maxHeartbeats 1600000 in
/-- The old occurrences of a longer list reply on the family: the old answer replies on the list of the old members which
they read, with the scalar read as a given old member.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
theorem oldPartWithin (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (on : S.On a {x | ∃ e, pick e = some x})
    (A : ControlledPacketTests F b (S.working a).controls ι)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) (old : ∃ e x, pick e = some x) (δ width : ℝ)
    (read : ∀ index : Fin (N + 1) → Fin v, ∀ on : S.On a (range index),
      ∀ flags : ∀ e i, PacketFlagEvaluation (Y (index e)).core ((A.withItems ((S.working a).items (index e))).test i),
      (∀ e e' i, (flags e i).lift = (flags e' i).lift) →
      ListReplyWithin ((S.working a).select index) A (fun e => Y (index e))
        (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) flags
        (fun e => G (index e)) (fun _ => (S.good a).sets δ) width) :
    ∃ (x₀ : Fin v) (B : OwnEstimates ((S.working a).select fun e => (pick e).getD x₀) A fun e => Y ((pick e).getD x₀)),
      (∀ e i, (B.evaluation e i).lift = (seed 0 i).lift) ∧
      (∀ e (h : (pick e).isSome = true) i, CutoffSeedAgreement (B.evaluation e i) (oldSeed x₀ (pick e) h (seed e i))) ∧
      (∀ e (on : S.On a {(pick e).getD x₀}) t ht,
        ((B.bounds e).transition t ht).truncation = (S.cuts a _ on).truncation t ht) ∧
      (∀ e (on : S.On a {(pick e).getD x₀}) l sign j t ht matchAt,
        ((B.bounds e).background_transition l sign j t ht matchAt).truncation =
          (S.cuts a _ on).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ e Q, Q.Refines ((S.working a).member ((pick e).getD x₀)) →
        PacketLabelGrowth (A.withItems ((S.working a).items ((pick e).getD x₀))) (B.evaluation e) Q
          (G ((pick e).getD x₀) Q)) ∧
      ∃ far : RateThreshold m, CommonFar A far ∧ ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u →
        ForwardTarget A far i u → GoodWindows (A.test i) (S.working a).controls.collarWindowConstant
          (Icc (u - width) (u + width))
          (packetRealSourcePath (A.test i)) ((S.good a).sets δ) u →
        SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant u := by
  classical
  obtain ⟨e₁, x₁, at₁⟩ := old
  have h₁ : (pick e₁).isSome = true := by rw [at₁]; rfl
  let x₀ : Fin v := (pick e₁).getD x₁
  let E₁ (e : Fin (N + 1)) (i : ι) : PacketFlagEvaluation (Y x₀).core ((A.withItems (items e)).test i) :=
    flagWithItems (S := items e₁) (oldSeed x₁ (pick e₁) h₁ (seed e₁ i))
  let index (e : Fin (N + 1)) : Fin v := (pick e).getD x₀
  let flags (e : Fin (N + 1)) (i : ι) :
      PacketFlagEvaluation (Y (index e)).core ((A.withItems ((S.working a).items (index e))).test i) :=
    flagWithItems (S := items e) (oldFlag x₀ (pick e) (seed e i) (E₁ e i))
  have flagLift (e : Fin (N + 1)) (i : ι) : (flags e i).lift = (seed 0 i).lift :=
    oldFlag_lift x₀ (pick e) (seed e i) (E₁ e i) (lifts e 0 i)
      ((oldSeed_lift x₁ (pick e₁) h₁ (seed e₁ i)).trans (lifts e₁ 0 i))
  have used : S.On a (range index) := by
    refine S.on_subset a _ _ ?_ on
    rintro _ ⟨e, rfl⟩
    show (pick e).getD x₀ ∈ {x | ∃ e, pick e = some x}
    cases h : pick e with
    | none =>
      refine ⟨e₁, ?_⟩
      show pick e₁ = some ((pick e₁).getD x₁)
      rw [at₁]
      rfl
    | some x => exact ⟨e, h⟩
  obtain ⟨B, liftB, cutoffB, truncB, backB, growthB, far, farRates, -, columnsB⟩ :=
    read index used flags (fun e e' i => (flagLift e i).trans (flagLift e' i).symm)
  refine ⟨x₀, B, fun e i => (liftB e i).trans (flagLift e i), fun e h i => ?_, fun e _ => truncB e,
    fun e _ => backB e, growthB, far, farRates, fun e i u after target good => columnsB e i u after target good⟩
  have agree : CutoffSeedAgreement (B.evaluation e i) (oldFlag x₀ (pick e) (seed e i) (E₁ e i)) := cutoffB e i
  rwa [oldFlag_eq x₀ (pick e) h] at agree

/-- The old occurrences read the full windows of the original answer. -/
theorem oldPart (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (on : S.On a {x | ∃ e, pick e = some x})
    (A : ControlledPacketTests F b (S.working a).controls ι) (angular : A.InAngularRooms) (carried : V.carrier.Carries A)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) (old : ∃ e x, pick e = some x) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (x₀ : Fin v) (B : OwnEstimates ((S.working a).select fun e => (pick e).getD x₀) A fun e => Y ((pick e).getD x₀)),
      (∀ e i, (B.evaluation e i).lift = (seed 0 i).lift) ∧
      (∀ e (h : (pick e).isSome = true) i, CutoffSeedAgreement (B.evaluation e i) (oldSeed x₀ (pick e) h (seed e i))) ∧
      (∀ e (on : S.On a {(pick e).getD x₀}) t ht,
        ((B.bounds e).transition t ht).truncation = (S.cuts a _ on).truncation t ht) ∧
      (∀ e (on : S.On a {(pick e).getD x₀}) l sign j t ht matchAt,
        ((B.bounds e).background_transition l sign j t ht matchAt).truncation =
          (S.cuts a _ on).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ e Q, Q.Refines ((S.working a).member ((pick e).getD x₀)) →
        PacketLabelGrowth (A.withItems ((S.working a).items ((pick e).getD x₀))) (B.evaluation e) Q
          (G ((pick e).getD x₀) Q)) ∧
      ∃ far : RateThreshold m, CommonFar A far ∧ ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u →
        ForwardTarget A far i u → GoodWindows (A.test i) (S.working a).controls.collarWindowConstant
          (Icc (u - (S.working a).controls.safeIntervalLength) (u + (S.working a).controls.safeIntervalLength))
          (packetRealSourcePath (A.test i)) ((S.good a).sets δ) u →
        SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant u :=
  oldPartWithin S a pick items on A seed lifts old δ (S.working a).controls.safeIntervalLength
    (fun index on flags lifts => S.reply a index on ι A angular carried flags lifts δ hδ)

end OwnPlanRequests

namespace OwnPlans

open OwnPlanRequests

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (own : OwnPlans V Z g) (S : ListAnswers V Y G)

set_option maxHeartbeats 3200000 in
/-- The reply of the longer list on a family with rate and gap comparisons: the old answer replies on the old
occurrences, the scalar replies on the controls of the answer with one evaluation for all its occurrences, and the two
replies are read together with the cross losses.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,223–241,407–429`. -/
theorem longReply_of_rates (cross : OwnCrossLosses Z) (a : S.Answer) (c₀ : Fin v) {N : ℕ}
    (pick : Fin (N + 1) → Option (Fin v)) (items : Fin (N + 1) → PacketRequest m n k b)
    (paid : ∀ e, Paid S a (items e) (pick e)) (fitted : ∀ e, own.toOwnPlanRequests.Fitted S a (pick e) (items e))
    (alike : ∀ e e', pick e = none → pick e' = none → items e = items e')
    (on : S.On a {x | ∃ e, pick e = some x})
    (A : ControlledPacketTests F b (S.working a).controls ι) (angular : A.InAngularRooms) (carried : V.carrier.Carries A)
    (rates : CommonFar A A.threshold)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, Cuts (Z := Z) S a (items e) (pick e) (cuts e)) (δ : ℝ) (hδ : 0 < δ) :
    ListReply (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y Z (pick e))
      cuts seed (fun e => extendedGrowth G g (pick e)) fun _ => (S.good a).sets δ := by
  classical
  have single (e : Fin (N + 1)) (x : Fin v) (h : pick e = some x) : S.On a {x} :=
    S.on_subset a {x | ∃ e, pick e = some x} {x} (singleton_subset_iff.mpr ⟨e, h⟩) on
  by_cases zed : ∃ e, pick e = none
  · obtain ⟨eZ, atZ⟩ := zed
    let J := items eZ
    have fitJ : own.toOwnPlanRequests.Fitted S a none J := by
      have h := fitted eZ
      rw [atZ] at h
      exact h
    let E₀ (i : ι) : PacketFlagEvaluation Z.core ((A.withItems J).test i) := zedSeed (pick eZ) atZ (seed eZ i)
    let zseed (e : Fin (N + 1)) (i : ι) : PacketFlagEvaluation Z.core ((A.withItems J).test i) :=
      flagWithItems (S := items e) (zedFlag (pick e) (seed e i) (flagWithItems (S := J) (E₀ i)))
    have zlift (e : Fin (N + 1)) (i : ι) : (zseed e i).lift = (seed 0 i).lift :=
      zedFlag_lift (pick e) (seed e i) _ (lifts e 0 i) ((zedSeed_lift (pick eZ) atZ (seed eZ i)).trans (lifts eZ 0 i))
    obtain ⟨EZ, DZ, liftZ, cutoffZ, truncZ, backZ, growthZ, namesZ, sourcesZ, controlZ, safeZ⟩ :=
      own.reply (S.working a).controls J fitJ.1 fitJ.2.1 fitJ.2.2.1 fitJ.2.2.2.1 fitJ.2.2.2.2.1
        A angular carried rates zseed fun e e' i => (zlift e i).trans (zlift e' i).symm
    have zedAgree (e : Fin (N + 1)) (h : pick e = none) (i : ι) :
        CutoffSeedAgreement (EZ i) (zedSeed (pick e) h (seed e i)) := by
      exact zedFlag_agree (pick e) h (seed e i) (flagWithItems (S := J) (E₀ i)) (EZ i) (cutoffZ e i)
    have zedLift (e : Fin (N + 1)) (i : ι) : (EZ i).lift = (seed e i).lift :=
      ((liftZ e i).trans (zlift e i)).trans (lifts 0 e i)
    have commonZ : CommonFar A DZ.threshold := fun d hd => by
      obtain ⟨t, ht, same⟩ := namesZ d hd
      exact same ▸ rates t ht
    by_cases old : ∃ e x, pick e = some x
    · obtain ⟨x₀, B, liftB, cutoffB, truncB, backB, growthB, far, farRates, columnsB⟩ :=
        oldPart S a pick items on A angular carried seed lifts old δ hδ
      let B' := B.consOwn DZ rates namesZ sourcesZ safeZ (NumericalChartFrameCrossControl.cutoffControl controlZ)
        (cross B J DZ rates angular namesZ sourcesZ controlZ)
      have columns : ∃ far' : RateThreshold m, CommonFar A far' ∧ ∀ p i (u : ℝ), (A.test i).geometry.commonStart < u →
          ForwardTarget A far' i u → GoodWindows (A.test i) (S.working a).controls.collarWindowConstant
            (Icc (u - (S.working a).controls.safeIntervalLength) (u + (S.working a).controls.safeIntervalLength))
            (packetRealSourcePath (A.test i)) ((S.good a).sets δ) u →
          SafeColumn (B'.evaluation p i) (B'.bounds p).threshold (B'.bounds p).constant u := by
        refine ⟨⟨DZ.threshold.comparisons ++ far.comparisons⟩, commonZ.append farRates, fun p i u after target good => ?_⟩
        have second : ForwardTarget A far i u :=
          ⟨target.1, target.2.1, fun d hd => target.2.2 d (List.mem_append_right _ hd)⟩
        refine Fin.cases ?_ (fun y => ?_) p
        · exact safeZ i u after fun d hd => target.2.2 d (List.mem_append_left _ hd)
        · exact columnsB y i u after second good
      choose M liftM agreeM truncM backM using fun e => occurrence a B' x₀ J (pick e) (items e) (paid e) (single e)
        (fun h => alike e eZ h atZ) (seed e) (cuts e) (chosen e)
        (fun h => ⟨ListMember.own B' (fun _ _ h => h) e.succ (growthB e), fun i => (liftB e i).trans (lifts 0 e i),
          cutoffB e h, fun on => ⟨truncB e on, backB e on⟩⟩)
        (fun h => ⟨ListMember.own B' (fun _ _ h => h) 0 growthZ, zedLift e, zedAgree e h,
          fun _ => ⟨truncZ, backZ⟩⟩)
      exact replyOfMembers lifts B' rates columns M liftM agreeM truncM backM
    · have allZ (e : Fin (N + 1)) : pick e = none := by
        rcases h : pick e with _ | x
        · rfl
        · exact (old ⟨e, x, h⟩).elim
      let B₀ : OwnEstimates (⟨(S.working a).controls, Fin.elim0⟩ : ListRequest m n k 0 b) A
          (Fin.elim0 : Fin 0 → FrameAtom C) :=
        OwnEstimates.empty (C := C) (⟨(S.working a).controls, Fin.elim0⟩ : ListRequest m n k 0 b) A
          (Fin.elim0 : Fin 0 → FrameAtom C)
      let B' := B₀.consOwn DZ rates namesZ sourcesZ safeZ (NumericalChartFrameCrossControl.cutoffControl controlZ)
        (cross B₀ J DZ rates angular namesZ sourcesZ controlZ)
      have columns : ∃ far' : RateThreshold m, CommonFar A far' ∧ ∀ p i (u : ℝ), (A.test i).geometry.commonStart < u →
          ForwardTarget A far' i u → GoodWindows (A.test i) (S.working a).controls.collarWindowConstant
            (Icc (u - (S.working a).controls.safeIntervalLength) (u + (S.working a).controls.safeIntervalLength))
            (packetRealSourcePath (A.test i)) ((S.good a).sets δ) u →
          SafeColumn (B'.evaluation p i) (B'.bounds p).threshold (B'.bounds p).constant u := by
        refine ⟨DZ.threshold, commonZ, fun p i u after target _ => ?_⟩
        refine Fin.cases ?_ (fun y => y.elim0) p
        exact safeZ i u after target.2.2
      choose M liftM agreeM truncM backM using fun e => occurrence a B' c₀ J (pick e) (items e) (paid e) (single e)
        (fun h => alike e eZ h atZ) (seed e) (cuts e) (chosen e)
        (fun h => absurd h (by rw [allZ e]; simp))
        (fun h => ⟨ListMember.own B' (fun _ _ h => h) 0 growthZ, zedLift e, zedAgree e h,
          fun _ => ⟨truncZ, backZ⟩⟩)
      exact replyOfMembers lifts B' rates columns M liftM agreeM truncM backM
  · obtain ⟨x₀, B, liftB, cutoffB, truncB, backB, growthB, far, farRates, columnsB⟩ :=
      oldPart S a pick items on A angular carried seed lifts (by
        rcases h : pick 0 with _ | x
        · exact (zed ⟨0, h⟩).elim
        · exact ⟨0, x, h⟩) δ hδ
    choose M liftM agreeM truncM backM using fun e => occurrence a B x₀ (items 0) (pick e) (items e) (paid e)
      (single e) (fun h => (zed ⟨e, h⟩).elim) (seed e) (cuts e) (chosen e)
      (fun h => ⟨ListMember.own B (fun _ _ h => h) e (growthB e), fun i => (liftB e i).trans (lifts 0 e i),
        cutoffB e h, fun on => ⟨truncB e on, backB e on⟩⟩)
      (fun h => (zed ⟨e, h⟩).elim)
    exact replyOfMembers lifts B rates ⟨far, farRates, columnsB⟩ M liftM agreeM truncM backM

/-- The reply of the longer list on every carried family in the angular rooms.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,223–241,407–429`. -/
theorem longReply (cross : OwnCrossLosses Z) (a : S.Answer) (c₀ : Fin v) {N : ℕ}
    (pick : Fin (N + 1) → Option (Fin v)) (items : Fin (N + 1) → PacketRequest m n k b)
    (paid : ∀ e, Paid S a (items e) (pick e)) (fitted : ∀ e, own.toOwnPlanRequests.Fitted S a (pick e) (items e))
    (alike : ∀ e e', pick e = none → pick e' = none → items e = items e')
    (on : S.On a {x | ∃ e, pick e = some x})
    (A : ControlledPacketTests F b (S.working a).controls ι) (angular : A.InAngularRooms) (carried : V.carrier.Carries A)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, Cuts (Z := Z) S a (items e) (pick e) (cuts e)) (δ : ℝ) (hδ : 0 < δ) :
    ListReply (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y Z (pick e))
      cuts seed (fun e => extendedGrowth G g (pick e)) fun _ => (S.good a).sets δ := by
  obtain ⟨K, rates, regular⟩ :=
    rateGapOrdinaryGrowth_of_first_vertical A (firstVerticalComparison_of_derivativeTaylor A)
  exact (own.longReply_of_rates S cross a c₀ pick items paid fitted alike on (rateGapInput A K rates regular) angular
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩ (rateGapInput_rates A rates regular) seed lifts
    cuts chosen δ hδ).of_rates

end OwnPlans

namespace OwnPlanRequests

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (own : OwnPlanRequests Z) (S : ListAnswers V Y G)

/-- The enlarged answer pays the requested part through the old
answer and the fitted requests of its members. -/
def extensionOn (c₀ : Fin v) (place : Fin w → Option (Fin v)) (A : LongAnswer S w)
    (P : Set (Fin w)) : Prop :=
  S.On A.inner (reads c₀ place P) ∧ ∀ e ∈ P,
    Paid S A.inner (A.items e) (place e) ∧ own.Fitted S A.inner (place e) (A.items e)

/-- The working requests of the enlarged answer. -/
def extensionWorking (A : LongAnswer S w) : ListRequest m n k w b :=
  ⟨(S.working A.inner).controls, A.items⟩

/-- The chosen truncations of a member of the enlarged answer. -/
def extensionCuts (c₀ : Fin v) (place : Fin w → Option (Fin v)) (A : LongAnswer S w)
    (e : Fin w) (on : own.extensionOn S c₀ place A {e}) :
    WorkingCuts (extendedList Y Z (place e)).core ((extensionWorking S A).member e) :=
  own.memberCuts S A.inner (A.items e) (place e)
    (fun x h => S.on_subset _ _ _ (singleton_subset_iff.mpr (Or.inr ⟨e, rfl, h⟩)) on.1)
    (on.2 e rfl).1 (on.2 e rfl).2

/-- Build the enlarged list answers with the specified sweeps and
replies. Fitting the requests uses only the old answers and the new
scalar's own finite plans.
Source: `03-separation.tex:91–112,132–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,95–158,223–241,245–354,407–432`. -/
def extendWith (c₀ : Fin v) (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
    (good : LongAnswer S w → GoodSweeps V.chart)
    (reply : ∀ A {u : ℕ} (index : Fin (u + 1) → Fin w)
      (on : own.extensionOn S c₀ place A (range index)) (ι : Type)
      (T : ControlledPacketTests F b (extensionWorking S A).controls ι), T.InAngularRooms → V.carrier.Carries T →
      ∀ seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (place (index e))).core
        ((T.withItems (A.items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ, 0 < δ →
      ListReply ((extensionWorking S A).select index) T (fun e => extendedList Y Z (place (index e)))
        (fun e => own.extensionCuts S c₀ place A (index e)
          ⟨S.on_subset _ _ _ (reads_mono (singleton_subset_iff.mpr (mem_range_self e))) on.1,
            fun x hx => on.2 x ((singleton_subset_iff.mpr (mem_range_self e)) hx)⟩)
        seed (fun e => extendedGrowth G g (place (index e))) (fun _ => (good A).sets δ)) :
    ListAnswers V (fun e => extendedList Y Z (place e)) (fun e => extendedGrowth G g (place e)) where
  Answer := LongAnswer S w
  working := extensionWorking S
  On := own.extensionOn S c₀ place
  on_subset A P P' sub on := ⟨S.on_subset _ _ _ (reads_mono sub) on.1, fun e he => on.2 e (sub he)⟩
  cuts A e on := own.extensionCuts S c₀ place A e on
  cuts_canonical A e on := own.memberCuts_canonical S A.inner (A.items e) (place e) _ _ _
  ordinary A e on t here := by
    have fitted := (on.2 e rfl).2
    rcases h : place e with _ | x
    · rw [h] at fitted
      exact own.box_ordinary t (fitted.2.2.2.2.1 (subset_closure here))
    · exact S.ordinary A.inner x (S.on_subset _ _ _ (singleton_subset_iff.mpr (Or.inr ⟨e, rfl, h⟩)) on.1) t here
  fits A e on := by
    obtain ⟨paid, fitted⟩ := on.2 e rfl
    have single : ∀ x, place e = some x → S.On A.inner {x} := fun x h =>
      S.on_subset _ _ _ (singleton_subset_iff.mpr (Or.inr ⟨e, rfl, h⟩)) on.1
    refine ⟨?_, ?_, ?_⟩
    · change FitsAll (extendedList Y Z (place e)).core (S.working A.inner).controls.ordinary
        ((S.working A.inner).controls.withItems (A.items e))
      rcases h : place e with _ | x
      · rw [h] at fitted
        exact fitted.2.2.2.1.demands subset_rfl subset_rfl (fun _ h => h) fun _ h => h
      · rw [h] at paid
        exact FitsAll.demands (S := (S.working A.inner).member x) (S.fits A.inner x (single x h)).1 subset_rfl paid.1
          paid.2.2.2.1 paid.2.2.2.2.2.2.1
    · change BackgroundRoomFits (extendedList Y Z (place e)).core
        (PacketRequest.empty (S.working A.inner).controls.ordinary) ((S.working A.inner).controls.withItems (A.items e))
      rcases h : place e with _ | x
      · rw [h] at fitted
        exact own.background_fits _ _ fitted.2.2.2.2.1
      · rw [h] at paid
        exact BackgroundRoomFits.demands (S.fits A.inner x (single x h)).2.1 subset_rfl paid.2.2.2.1 paid.2.2.2.2.2.2.1
    · change RoomInRequirements ((S.working A.inner).controls.withItems (A.items e))
      rcases h : place e with _ | x
      · rw [h] at fitted
        exact fitted.2.2.2.2.2
      · rw [h] at paid
        exact fun U listed near => (S.fits A.inner x (single x h)).2.2 U (paid.2.2.2.2.2.2.2.2.2.2.2.2.2 U listed) near
  initial R := by
    obtain ⟨ceiling, positive, serveAll⟩ := own.initialAnswer S c₀ R
    refine ⟨ceiling, positive, fun Rw alikeW => ?_⟩
    obtain ⟨room, opened, center, bound, W₀, serve⟩ := serveAll Rw alikeW
    refine ⟨room, opened, center, bound, W₀, fun R' alike below => ?_⟩
    obtain ⟨a, J, on, each, later, joins, wide, jet, taylor, agree⟩ := serve R' alike below
    exact ⟨⟨a, fun _ => J⟩, _, ⟨S.on_subset _ _ _ (subset_univ _) on, fun e _ => each (place e)⟩, fun _ => rfl, later,
      joins, wide, jet, taylor, agree⟩
  later A P R some on extension := by
    obtain ⟨a', I', on', each, paid, joins, room, -⟩ := own.laterAnswer S c₀ place injective A.inner A.items P R some
      on.1 (fun e he => (on.2 e he).1) (fun e he => (on.2 e he).2) extension (fun _ => True)
      fun asks _ _ _ _ later => by
        obtain ⟨a', on', each, joins', kept⟩ := S.later A.inner (reads c₀ place P) asks ⟨c₀, Or.inl rfl⟩ on.1 later
        exact ⟨a', on', each, joins', kept, trivial⟩
    exact ⟨⟨a', I'⟩, ⟨on', each⟩, paid, joins, room⟩
  later_bounded A P some on joinless R₀ T := by
    let asks₀ : ListRequest m n k v b := ⟨R₀.controls, fun x => gatherDemands ((S.working A.inner).items x)
      (fun e => R₀.member e) (readersOf place P x)⟩
    obtain ⟨bound, serve⟩ := S.later_bounded A.inner (reads c₀ place P) ⟨c₀, Or.inl rfl⟩ on.1 joinless asks₀ T
    refine ⟨bound, fun R joinsR same jetR taylorR extension => ?_⟩
    have memberSame (e : Fin w) (he : e ∈ P) : (R₀.member e).SameListItems (R.member e) := by
      change (R₀.controls.withItems (R₀.items e)).SameListItems (R.controls.withItems (R.items e))
      rw [same e he]
      exact PacketRequest.withItems_sameListItems joinsR
    have memberWords (e : Fin w) (he : e ∈ P) : (R.member e).derivatives = (R₀.member e).derivatives :=
      (congrArg PacketRequest.derivatives (same e he) : (R.items e).derivatives = (R₀.items e).derivatives)
    have askedSame (x : Fin v) : gatherDemands ((S.working A.inner).items x) (fun e => R.member e)
        (readersOf place P x) = asks₀.items x := by
      refine gatherDemands_congr _ _ fun e he X => joinDemands_congr X (memberSame e ?_) (memberWords e ?_) <;>
      · simp only [readersOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at he
        exact he.1
    obtain ⟨a', I', on', each, paid, joins, room, jet, taylor⟩ := own.laterAnswer S c₀ place injective A.inner A.items
      P R some on.1 (fun e he => (on.2 e he).1) (fun e he => (on.2 e he).2) extension
      (fun a' => (S.working a').controls.jetOrder ≤ bound ∧ (S.working a').controls.taylorOrder ≤ bound)
      fun asks items joinsAsks jetAsks taylorAsks later => serve asks (joinsAsks.trans joinsR)
        (fun x _ => (items x).trans (askedSame x)) (jetAsks.trans_le jetR) (taylorAsks.trans_le taylorR) later
    exact ⟨⟨a', I'⟩, ⟨on', each⟩, paid, joins, room, jet, taylor⟩
  good := good
  reply := reply

end OwnPlanRequests

namespace OwnPlans

open OwnPlanRequests

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (own : OwnPlans V Z g) (S : ListAnswers V Y G)

/-- A scalar with its own plans extends the answered requests of a list. An answer of the longer list is an answer of
the old list, on a given old member and on the old members of a part, with the demands of each member.
Source: `03-separation.tex:91–112,132–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,95–158,223–241,245–354,407–432`. -/
def extend (cross : OwnCrossLosses Z) (c₀ : Fin v) (place : Fin w → Option (Fin v))
    (injective : Function.Injective place) :
    ListAnswers V (fun e => extendedList Y Z (place e)) (fun e => extendedGrowth G g (place e)) :=
  own.toOwnPlanRequests.extendWith S c₀ place injective (fun A => S.good A.inner)
    (fun A {u} index on ι T angular carried seed lifts δ hδ => by
      have single (e : Fin (u + 1)) := on.2 (index e) (mem_range_self e)
      exact own.longReply S cross A.inner c₀ (fun e => place (index e)) (fun e => A.items (index e))
        (fun e => (single e).1) (fun e => (single e).2)
        (fun e e' h h' => congrArg A.items (injective (h.trans h'.symm)))
        (S.on_subset _ _ _ (fun x ⟨e, h⟩ => Or.inr ⟨index e, mem_range_self e, h⟩) on.1) T angular carried seed lifts _
        (fun e => own.toOwnPlanRequests.memberCuts_chosen S A.inner (A.items (index e)) (place (index e)) _ _ _) δ hδ)

end OwnPlans

/-- The law of a finite list passes to a scalar with its own plans over the chart of the list, over the same chart, the
same neighbourhood and the same number of real jets.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,90–158,223–241,245–354,407–432,663–673`. -/
theorem FiniteListLaw.appendOwn {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
    {Y : Fin v → FrameAtom C} (law : FiniteListLaw V near order Y) (c₀ : Fin v) (Z : FrameAtom C)
    (marks : TerminalMarksFree Z.core.toPacketAtlas) (reads : ReadsAtMarks V.carrier V.mark Z.core)
    (coherent : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Z.core R, PacketCoherence Z.core order plan)
    (answers : ∃ g : PacketRequest m n k b → ℝ, (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧
      Nonempty (OwnPlans V Z g))
    (inside : Z.core.realDomain ⊆ C.realDomain) (pruned : ZeroPrefixPruned Z.core) :
    FiniteListLaw V near order (Fin.snoc (α := fun _ => FrameAtom C) Y Z) := by
  obtain ⟨service, backgrounds, old, readsOld, coherence, ⟨G, shape, ⟨S⟩⟩, insideOld, prunedOld⟩ := law
  obtain ⟨g, shaped, ⟨own⟩⟩ := answers
  have same : (Fin.snoc (α := fun _ => FrameAtom C) Y Z) = fun e => extendedList Y Z (finSuccEquivLast e) := by
    funext e
    refine Fin.lastCases ?_ (fun x => ?_) e
    · rw [Fin.snoc_last, finSuccEquivLast_last]
      rfl
    · rw [Fin.snoc_castSucc, finSuccEquivLast_castSucc]
      rfl
  rw [same]
  refine ⟨service, backgrounds, fun e => ?_, ⟨readsOld.1, fun e => ?_⟩, fun e plan => ?_,
    ⟨fun e => extendedGrowth G g (finSuccEquivLast e), fun e P Q alike => ?_,
    ⟨own.extend S (ownCrossLosses Z) c₀ finSuccEquivLast finSuccEquivLast.injective⟩⟩, fun e => ?_, fun e => ?_⟩
  · rcases finSuccEquivLast e with _ | x
    · exact marks
    · exact old x
  · rcases finSuccEquivLast e with _ | x
    · exact reads
    · exact readsOld.2 x
  · have each : ∀ (q : Option (Fin v)) (plan : ∀ R : PacketRequest m n k b,
        PlannedPacketRequest (extendedList Y Z q).core R), PacketCoherence (extendedList Y Z q).core order plan := by
      rintro (_ | x) plan
      · exact coherent plan
      · exact coherence x plan
    exact each _ plan
  · have each : ∀ q : Option (Fin v), extendedGrowth G g q P = extendedGrowth G g q Q := by
      rintro (_ | x)
      · exact shaped P Q alike
      · exact shape x P Q alike
    exact each _
  · rcases finSuccEquivLast e with _ | x
    · exact inside
    · exact insideOld x
  · rcases finSuccEquivLast e with _ | x
    · exact pruned
    · exact prunedOld x

/-- The law of a list over a frame passes to a scalar with its own plans over every chart of the frame, read at the
marks of every chart and coherent at every number of real jets.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,90–158,223–241,245–354,407–432,663–673`. -/
theorem ListedLaw.appendOwn {Y : Fin v → FrameAtom C} (law : ListedLaw C Y) (Z : FrameAtom C)
    (marks : TerminalMarksFree Z.core.toPacketAtlas)
    (reads : ∀ V : ServedChart C, ReadsAtMarks V.carrier V.mark Z.core)
    (coherent : ∀ (order : ℕ) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Z.core R),
      PacketCoherence Z.core order plan)
    (answers : ∀ V : ServedChart C, ∃ g : PacketRequest m n k b → ℝ, (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧
      Nonempty (OwnPlans V Z g))
    (inside : Z.core.realDomain ⊆ C.realDomain) (pruned : ZeroPrefixPruned Z.core) :
    ListedLaw C (Fin.snoc (α := fun _ => FrameAtom C) Y Z) := by
  obtain ⟨V, near, order, finite, rooms, regime, c₀, context⟩ := law
  exact ⟨V, near, order, finite.appendOwn c₀ Z marks (reads V) (coherent order) (answers V) inside pruned, rooms,
    regime, Fin.castSucc c₀, by rw [Fin.snoc_castSucc]; exact context⟩

namespace ReserveDraft

variable {Y : Fin v → FrameAtom C} {Z : FrameAtom C} {V : ServedChart C}
  {G : Fin v → PacketRequest m n k b → ℝ}

set_option maxHeartbeats 1600000 in
/-- The old occurrences read the literal selected reply with its safe columns. -/
theorem PreparedListAnswers.oldPart (S : PreparedListAnswers V Y G) (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (on : S.On a {x | ∃ e, pick e = some x})
    {W : PacketRequest m n k b} (reference : ControlledPacketTests F b W ι)
    (fit : (S.admission a).Refines W) (order : (S.admission a).taylorOrder = W.taylorOrder)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference) :
    let A := reference.weaken ((refines_replyReference (S.working a).controls (S.reserve_nonnegative a)).trans fit) order
    ∀ (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
      (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
      (old : ∃ e x, pick e = some x) (δ : ℝ) (hδ : 0 < δ),
    ∃ (x₀ : Fin v) (B : OwnEstimates ((S.working a).select fun e => (pick e).getD x₀) A fun e => Y ((pick e).getD x₀)),
      (∀ e i, (B.evaluation e i).lift = (seed 0 i).lift) ∧
      (∀ e (h : (pick e).isSome = true) i, CutoffSeedAgreement (B.evaluation e i) (oldSeed x₀ (pick e) h (seed e i))) ∧
      (∀ e (on : S.On a {(pick e).getD x₀}) t ht,
        ((B.bounds e).transition t ht).truncation = (S.cuts a _ on).truncation t ht) ∧
      (∀ e (on : S.On a {(pick e).getD x₀}) l sign j t ht matchAt,
        ((B.bounds e).background_transition l sign j t ht matchAt).truncation =
          (S.cuts a _ on).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ e Q, Q.Refines ((S.working a).member ((pick e).getD x₀)) →
        PacketLabelGrowth (A.withItems ((S.working a).items ((pick e).getD x₀))) (B.evaluation e) Q
          (G ((pick e).getD x₀) Q)) ∧
      ∃ far : RateThreshold m, CommonFar A far ∧ ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u →
        ForwardTarget A far i u → GoodWindows (A.test i) (S.working a).controls.collarWindowConstant
          (Icc (u - (S.working a).controls.safeIntervalLength) (u + (S.working a).controls.safeIntervalLength))
          (packetRealSourcePath (A.test i)) ((S.good a).sets δ) u →
        SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant u := by
  classical
  dsimp only
  intro seed lifts old δ hδ
  let A := reference.weaken ((refines_replyReference (S.working a).controls (S.reserve_nonnegative a)).trans fit) order
  obtain ⟨e₁, x₁, at₁⟩ := old
  have h₁ : (pick e₁).isSome = true := by rw [at₁]; rfl
  let x₀ : Fin v := (pick e₁).getD x₁
  let E₁ (e : Fin (N + 1)) (i : ι) : PacketFlagEvaluation (Y x₀).core ((A.withItems (items e)).test i) :=
    flagWithItems (S := items e₁) (oldSeed x₁ (pick e₁) h₁ (seed e₁ i))
  let index (e : Fin (N + 1)) : Fin v := (pick e).getD x₀
  let flags (e : Fin (N + 1)) (i : ι) :
      PacketFlagEvaluation (Y (index e)).core ((A.withItems ((S.working a).items (index e))).test i) :=
    flagWithItems (S := items e) (oldFlag x₀ (pick e) (seed e i) (E₁ e i))
  have flagLift (e : Fin (N + 1)) (i : ι) : (flags e i).lift = (seed 0 i).lift :=
    oldFlag_lift x₀ (pick e) (seed e i) (E₁ e i) (lifts e 0 i)
      ((oldSeed_lift x₁ (pick e₁) h₁ (seed e₁ i)).trans (lifts e₁ 0 i))
  have used : S.On a (range index) := by
    refine S.on_subset a _ _ ?_ on
    rintro _ ⟨e, rfl⟩
    show (pick e).getD x₀ ∈ {x | ∃ e, pick e = some x}
    cases h : pick e with
    | none =>
      refine ⟨e₁, ?_⟩
      show pick e₁ = some ((pick e₁).getD x₁)
      rw [at₁]
      rfl
    | some x => exact ⟨e, h⟩
  obtain ⟨B, liftB, cutoffB, truncB, backB, growthB, far, farRates, -, columnsB⟩ :=
    S.reply_on_admission a index used reference fit order angular carried flags
      (fun e e' i => (flagLift e i).trans (flagLift e' i).symm) δ hδ
  refine ⟨x₀, B, fun e i => (liftB e i).trans (flagLift e i), fun e h i => ?_, fun e _ => truncB e,
    fun e _ => backB e, growthB, far, farRates, fun e i u after target good => columnsB e i u after target good⟩
  have agree : CutoffSeedAgreement (B.evaluation e i) (oldFlag x₀ (pick e) (seed e i) (E₁ e i)) := cutoffB e i
  rwa [oldFlag_eq x₀ (pick e) h] at agree

#print axioms PreparedListAnswers.oldPart

end ReserveDraft

#print axioms CrossLossBetween.mono
#print axioms ownCrossLosses
#print axioms OwnEstimates.consOwnWithColumns
#print axioms OwnEstimates.consOwn
#print axioms OwnEstimates.empty
#print axioms replyOfMembersWithin
#print axioms replyOfMembers
#print axioms OwnPlanRequests.memberCuts_chosen
#print axioms OwnPlanRequests.initialAnswer
#print axioms OwnPlanRequests.laterAnswer
#print axioms OwnPlanRequests.occurrence
#print axioms OwnPlanRequests.oldPartWithin
#print axioms OwnPlanRequests.oldPart
#print axioms OwnPlans.longReply_of_rates
#print axioms OwnPlans.longReply
#print axioms OwnPlanRequests.extendWith
#print axioms OwnPlans.extend
#print axioms FiniteListLaw.appendOwn
#print axioms ListedLaw.appendOwn

end Hilbert16.CleanRoom.JointGrowth
