import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BoundedWordStrips
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FinitePreparedLeavesCut
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedLiftAt
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBoundedJointSource
import Hilbert16.CleanRoom.Calculus.PreparedBoundedPointLift
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.PreparedWindowTerminal
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Separation.SuccessorFamilies
/-! # Derivative companions of one bounded sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- The point sampler uses only the chosen root request and its
history admission. -/
abbrev PreparedBoundedPointLiftOn (R : PacketRequest m n k b)
    (admits : ControlledHistoryFamily D R → Prop) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∃ (jets : ℕ) (side width : ℝ) (θ : Fin m → ℝ), (∀ j, 0 < θ j) ∧
  ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
    (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ R.ordinary.smaller →
  ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag)
    (controls : FamilyControls m), A.WithinWindowControls controls → D.carrier.Carries A →
    (∀ i, lift i = mark (A.test i).path.freeLog) →
  ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
  ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
    (∀ q, 0 ≤ signedHeight sign (z q)) →
    (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
    (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max Lc 0) ≤ (z q).re) →
    (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
    ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R), StrictMono ψ ∧ admits S ∧
      ClockValuesAtMost S.family.threshold 0 ∧ BoundedTestStrips S.family.test ∧ WithinControls S.family K H side ∧
      (∀ q, (S.family.test q).workingAnchor - R.backstep + Lc ≤ (z (ψ q)).re) ∧
      ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (S.family.test q) (S.evaluation q) sign j
        (z (ψ q))

/-- Place the derivative companions at the sample's working cut and
prescribed ceiling.
Source: `03-separation.tex:91–112,142–147,1211–1299,1335–1392`;
`04-calculus.tex:42–77,494–605,695–817`. -/
private theorem preparedBoundedJoint_of_samplesAt {hm : 0 < m} (Dc : DerivativeChain C hm)
    {R : PacketRequest m n k b} {admits : ControlledHistoryFamily D R → Prop}
    {θ : Fin m → ℝ} {jets : ℕ} {side width : ℝ}
    (sample : PreparedBoundedPointSamplesAt R admits mark θ jets side width) :
      ∀ (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ))
        (lag : ℝ) (Rw : List (ComplexDerivativeSlot (n + k)) → PacketRequest m n k b),
        (∀ w, w.length ≤ L → (Rw w).backstep = R.backstep) →
        (∀ T : ControlledHistoryFamily D R, admits T → ClockValuesAtMost T.family.threshold 0 →
          ∃ U : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L → ControlledHistoryFamily (Dc.data w) (Rw w),
            (∀ w hw, FamilyFollows (U w hw) T) ∧
            ∀ x ∈ leaves, ∀ h : x.1.length ≤ L, TerminalLeafPlacementAtWorkingCut (U x.1 h) x.2.1 lag) →
        ∀ {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}
          (c : CoreConfiguration D continuation room words),
          room ⊆ R.ordinary.smaller → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A →
          wordBound c.request' ≤ L → jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder →
          side ≤ (D.plan c.Q).working.minimumSideWeight → (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j) →
          PreparedBoundedJointAlong c Dc leaves (width + 2 * max lag 0) lag := by
  intro L leaves lag Rw backstep companions room words c inside marked within length jet taylor minSide angles
  have fits : (D.plan c.Q).working.ordinary.larger ⊆ R.ordinary.smaller :=
    subset_closure.trans (c.closed.trans inside)
  obtain ⟨controls, admitted⟩ := within
  obtain ⟨-, -, -, -, -, -, -, -, jetWorking, taylorWorking, -, -, -, -⟩ := c.working
  obtain ⟨Kc, Hc, points⟩ := sample (D.plan c.Q).working (jet.trans jetWorking)
    (taylor.trans taylorWorking) minSide angles fits c.ι c.A
    (fun i => (c.seed i).lift) controls admitted c.carried marked
  refine ⟨Rw, Kc.constant, side, Kc.polylogPower, fun sign j i z inRoom heights below lead far => ?_⟩
  obtain ⟨ψ, T, strict, admitted, clock, bounded, controlsT, past, holds⟩ :=
    points lag sign j i z inRoom heights below (Filter.Eventually.of_forall fun q => by
      have h := lead q
      unfold familyLead at h
      linarith) far
  obtain ⟨U, follows, terminal⟩ := companions T admitted clock
  refine ⟨ψ, R, fun q => T.family.test q, strict,
    fun w hw => U w (hw.trans length), ?_, fun x hx hw => terminal x hx (hw.trans length)⟩
  intro w hw
  have read := follows w (hw.trans length)
  have back := backstep w (hw.trans length)
  have bounds := read.within _ _ _ controlsT
  refine ⟨read.boundedTestStrips back.le bounded, ?_, ?_, fun q => read.clauses (holds q), read.same⟩
  · intro q
    rw [(read.same q).2.1, back]
    exact past q
  · intro q
    exact ⟨((U w (hw.trans length)).family.geometry_bound q).trans bounds.2.1,
      (bounds.2.2.2.2 q).2.2, (bounds.2.2.2.2 q).1⟩

/-- The selected sample fixes its contour before the derivative
companions and finite terminal placements are chosen. Companions
follow the sampled history, carrying their own terminal placements
at its working cut.
Source: `03-separation.tex:91–112,142–147,1211–1299,1335–1392` and
`04-calculus.tex:42–77,494–605,695–817`. -/
theorem preparedBoundedJoint_of_fixedLift {hm : 0 < m} (Dc : DerivativeChain C hm)
    {R : PacketRequest m n k b} {admits : ControlledHistoryFamily D R → Prop}
    (lift : PreparedBoundedPointLiftOn R admits mark) :
    ∃ (jets : ℕ) (side width : ℝ) (θ : Fin m → ℝ), (∀ j, 0 < θ j) ∧
      ∀ (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ))
        (lag : ℝ) (Rw : List (ComplexDerivativeSlot (n + k)) → PacketRequest m n k b),
        (∀ w, w.length ≤ L → (Rw w).backstep = R.backstep) →
        (∀ T : ControlledHistoryFamily D R, admits T → ClockValuesAtMost T.family.threshold 0 →
          ∃ U : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L → ControlledHistoryFamily (Dc.data w) (Rw w),
            (∀ w hw, FamilyFollows (U w hw) T) ∧
            ∀ x ∈ leaves, ∀ h : x.1.length ≤ L, TerminalLeafPlacementAtWorkingCut (U x.1 h) x.2.1 lag) →
        ∀ {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}
          (c : CoreConfiguration D continuation room words),
          room ⊆ R.ordinary.smaller → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A →
          wordBound c.request' ≤ L → jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder →
          side ≤ (D.plan c.Q).working.minimumSideWeight → (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j) →
          PreparedBoundedJointAlong c Dc leaves (width + 2 * max lag 0) lag := by
  obtain ⟨jets, side, width, θ, θ0, sample⟩ := lift
  exact ⟨jets, side, width, θ, θ0, preparedBoundedJoint_of_samplesAt Dc sample⟩

#print axioms preparedBoundedJoint_of_fixedLift

set_option maxHeartbeats 6500000 in
/-- The chosen terminal placements keep the ceiling and working cut
of the root's bounded point lift.
Source: `03-separation.tex:91–147,1211–1299,1335–1392` and
`04-calculus.tex:42–77,494–605,695–817`. -/
theorem preparedBoundedJointAt_of_placedLift {hm : 0 < m} (Dc : DerivativeChain C hm)
    {P : PreparedTerminalSuccessors D} {a : P.Answer} {cap : Fin m → ℝ}
    (lift : PreparedBoundedPointLiftAt P a mark cap)
    {L : ℕ} (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ))
    (length : ∀ x ∈ leaves, x.1.length ≤ L) (lag : ℝ)
    (Rw : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ L} → PacketRequest m n k b)
    (sharedBackstep : ∀ w, (Rw w).backstep = (P.request a).backstep)
    (fromLift : ∀ T : ControlledHistoryFamily D (P.request a), P.admits a T →
      ClockValuesAtMost T.family.threshold 0 →
      ∃ U : ∀ w, ControlledHistoryFamily (Dc.data w.val) (Rw w),
        (∀ w, FamilyFollows (U w) T) ∧
        ∀ x (hx : x ∈ leaves), TerminalLeafPlacementAtWorkingCut (U ⟨x.1, length x hx⟩) x.2.1 lag) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side lead : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧
      ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words),
        room ⊆ U → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A → wordBound c.request' ≤ L →
        jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder → side ≤ (D.plan c.Q).working.minimumSideWeight →
        (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ cap j) →
        PreparedBoundedJointAlong c Dc leaves lead lag := by
  classical
  obtain ⟨jets, side, width, sample⟩ := lift
  let rq (w : List (ComplexDerivativeSlot (n + k))) := if hw : w.length ≤ L then Rw ⟨w, hw⟩ else P.request a
  have requestEq (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ L) : Rw ⟨w, hw⟩ = rq w := by
    simp [rq, hw]
  have back (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ L) :
      (rq w).backstep = (P.request a).backstep :=
    (congrArg PacketRequest.backstep (requestEq w hw).symm).trans (sharedBackstep ⟨w, hw⟩)
  have companions (T : ControlledHistoryFamily D (P.request a)) (admitted : P.admits a T)
      (clock : ClockValuesAtMost T.family.threshold 0) :
      ∃ U : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L → ControlledHistoryFamily (Dc.data w) (rq w),
        (∀ w hw, FamilyFollows (U w hw) T) ∧
        ∀ x ∈ leaves, ∀ h : x.1.length ≤ L, TerminalLeafPlacementAtWorkingCut (U x.1 h) x.2.1 lag := by
    obtain ⟨U, follows, terminal⟩ := fromLift T admitted clock
    refine ⟨fun w hw => (requestEq w hw) ▸ U ⟨w, hw⟩, ?_, ?_⟩
    · intro w hw
      have cast {Q'} (eq : Rw ⟨w, hw⟩ = Q') : FamilyFollows (eq ▸ U ⟨w, hw⟩) T := by
        cases eq
        exact follows ⟨w, hw⟩
      exact cast (requestEq w hw)
    · intro x hx hw
      have cast {Q'} (eq : Rw ⟨x.1, hw⟩ = Q') :
          TerminalLeafPlacementAtWorkingCut (eq ▸ U ⟨x.1, hw⟩) x.2.1 lag := by
        cases eq
        exact terminal x hx
      exact cast (requestEq x.1 hw)
  refine ⟨(P.request a).ordinary.smaller, jets, side, width + 2 * max lag 0,
    (P.request a).ordinary.smaller_open, (P.request a).ordinary.contains_germ, ?_⟩
  intro _ _ c
  exact preparedBoundedJoint_of_samplesAt Dc sample L leaves lag rq back companions c

/-- The placed finite calculation is read on a bounded family at an
input ceiling, with the room, orders, side bound and leads fixed. -/
abbrev PreparedBoundedJointAtCeiling (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) {hm : 0 < m} (Dc : DerivativeChain C hm)
    (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)) (cap : Fin m → ℝ) : Prop :=
  ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side lead lag : ℝ),
    IsOpen U ∧ complexify b ∈ U ∧
    ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words),
      room ⊆ U → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A → wordBound c.request' ≤ L →
      jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder → side ≤ (D.plan c.Q).working.minimumSideWeight →
      (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ cap j) →
      PreparedBoundedJointAlong c Dc leaves lead lag

private theorem preparedBoundedJointOf_selectedLift (allowed : (Fin m → ℝ) → Prop)
    (initial : ∀ R : PacketRequest m n k b, R.retainedJoins = ∅ →
      ∃ (P : PreparedTerminalSuccessors D) (a : P.Answer) (cap : Fin m → ℝ),
        R.Refines (P.request a) ∧ (P.request a).retainedJoins = ∅ ∧ allowed cap ∧
        PreparedBoundedPointLiftAt P a mark cap)
    (hm : 0 < m) (positive : C.tree.array.IsPositive)
    (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)) (finite : leaves.Finite)
    (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (zero : ∀ x ∈ leaves, ∀ (p : Fin m) (c : ℝ), c < x.2.1 p →
      ZeroSubtree (retainedWordPacket hm C D x.1).1.tree
        (PacketLabel.child p (prefixCoefficients x.2.1 p) c)) :
    ∃ cap, allowed cap ∧
      PreparedBoundedJointAtCeiling continuation mark (retainedChain hm C D positive) L leaves cap := by
  obtain ⟨r, hr, place⟩ :=
    PreparedTerminalSuccessors.finiteLeavesAtWorkingCut (D := D) hm L leaves finite length zero
  let Q : PacketRequest m n k b := PacketRequest.empty (concentricRoom b (half_pos hr))
  have roomFit : Q.ordinary.larger ⊆ Metric.closedBall (complexify b) r := by
    intro x hx
    have bound : dist x (complexify b) < 2 * (r / 2) := Metric.mem_ball.mp hx
    exact Metric.mem_closedBall.mpr (by linarith)
  obtain ⟨B, joins, prepare⟩ := place Q rfl roomFit
  obtain ⟨P, a, cap, refines, joinless, capAllowed, lift⟩ := initial B joins
  obtain ⟨lag, Rw, _, refinesWord, fromLift⟩ := prepare P a refines joinless
  obtain ⟨U, jets, side, lead, opened, contains, reply⟩ :=
    preparedBoundedJointAt_of_placedLift (continuation := continuation) (retainedChain hm C D positive)
      lift leaves length lag Rw (fun w => (refinesWord w).2.2) fromLift
  exact ⟨cap, capAllowed, U, jets, side, lead, lag, opened, contains, reply⟩

/-- The finite terminal placements keep the prescribed ceiling of
the chosen bounded point lift.
Source: `03-separation.tex:91–147,1211–1299,1335–1392` and
`04-calculus.tex:42–77,494–605,695–817`. -/
theorem preparedBoundedJointAt_of_lift (cap : Fin m → ℝ)
    (initial : ∀ R : PacketRequest m n k b, R.retainedJoins = ∅ →
      ∃ (P : PreparedTerminalSuccessors D) (a : P.Answer),
        R.Refines (P.request a) ∧ (P.request a).retainedJoins = ∅ ∧ PreparedBoundedPointLiftAt P a mark cap)
    (hm : 0 < m) (positive : C.tree.array.IsPositive)
    (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)) (finite : leaves.Finite)
    (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (zero : ∀ x ∈ leaves, ∀ (p : Fin m) (c : ℝ), c < x.2.1 p →
      ZeroSubtree (retainedWordPacket hm C D x.1).1.tree
        (PacketLabel.child p (prefixCoefficients x.2.1 p) c)) :
    PreparedBoundedJointAtCeiling continuation mark (retainedChain hm C D positive) L leaves cap := by
  obtain ⟨selected, eq, reply⟩ :=
    preparedBoundedJointOf_selectedLift (fun selected => selected = cap) (fun R joins => by
      obtain ⟨P, a, refines, joinless, lift⟩ := initial R joins
      exact ⟨P, a, cap, refines, joinless, rfl, lift⟩) hm positive L leaves finite length zero
  exact eq ▸ reply

namespace OwnAnswers

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "WindowHistories" => (P.windowTrackedHistories service regime within)

/-- The native window histories choose an inside ceiling for a fixed finite
terminal calculation. It is one quarter of the angles of the actual
working answer of the joinless request selected by the placements.
Source: `03-separation.tex:91–147,1211–1299,1335–1392` and
`04-calculus.tex:42–77,494–605,695–817`. -/
theorem exists_preparedBoundedJointAt_of_nativeWindow (hm : 0 < m) (positive : C.tree.array.IsPositive)
    (later : (WindowHistories).LaterFamilies) (targets : (WindowHistories).TargetFamilies)
    (probes : (WindowHistories).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (continuation : RoomComplexPathSupply C ((WindowHistories).datum regime later targets probes order coherence))
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (orders : ∀ B, 10 ≤ (P.plan B).working.taylorOrder)
    (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ))
    (finite : leaves.Finite) (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (zero : let D := (WindowHistories).datum regime later targets probes order coherence
      ∀ x ∈ leaves, ∀ (p : Fin m) (t : ℝ), t < x.2.1 p →
        ZeroSubtree (retainedWordPacket hm C D x.1).1.tree
          (PacketLabel.child p (prefixCoefficients x.2.1 p) t)) :
    let D := (WindowHistories).datum regime later targets probes order coherence
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧
      PreparedBoundedJointAtCeiling continuation V.mark (retainedChain hm C D positive) L leaves cap := by
  intro D
  refine preparedBoundedJointOf_selectedLift (fun cap => ∀ j, 0 < cap j) ?_ hm positive L leaves finite length zero
  intro B joins
  let a := P.first B
  let working := P.answers.working a
  let terminal := P.windowTerminalSuccessors (within := within) later targets probes order coherence
    working.ordinary (within.1 B) window backgrounds
  obtain ⟨bound, jets, taylor, below⟩ := within.2 a
  obtain ⟨depth, orderJets, lead, lead0, serve⟩ := window bound working jets taylor below
  obtain ⟨side, served⟩ := serve working (PacketRequest.SameBeforeCeiling.refl working) (fun _ => le_rfl)
  let cap (j : Fin m) : ℝ := working.maximumJoinEpsilon j / 4
  have capFits (j : Fin m) : 4 * cap j ≤ working.maximumJoinEpsilon j := by dsimp [cap]; linarith
  refine ⟨terminal, a, cap, (P.paid B).1, (P.joins B).trans joins,
    fun j => div_pos (working.maximumJoinEpsilon_positive j) (by norm_num), ?_⟩
  exact preparedBoundedPointLiftAt_of_nativeWindow later targets probes order coherence window backgrounds
    a (within.1 B) served lead0 (orders B) cap capFits

#print axioms exists_preparedBoundedJointAt_of_nativeWindow

end OwnAnswers

#print axioms preparedBoundedJointAt_of_placedLift
#print axioms preparedBoundedJointAt_of_lift

end Hilbert16.CleanRoom.JointGrowth
