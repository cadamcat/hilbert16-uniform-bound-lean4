import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWordBounds
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Negative-child replies at a common contour angle -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- With the labels and transition budgets fixed, one angle works for
the native negative-child reply at any finite derivative request.
Source: `03-separation.tex:91–112,1211–1218`;
`04-calculus.tex:417–429,458–481,494–537`. -/
def NegativeCoreAskedAfterAtAngle (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (request : PacketRequest m n k b) (angle : ℝ) : Prop :=
  ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))),
    ∃ (J : ℕ) (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)) (lead lower : ℝ),
      IsOpen room ∧ complexify b ∈ room ∧ 0 ≤ lead ∧
      ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
        J ≤ words.jetOrder → J ≤ words.taylorOrder →
      ∀ (bound : ℕ) (request' : PacketRequest m n k b), words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ angle) → GapTransitionsAtJoins request' →
      ∀ demand Q : PacketRequest m n k b,
        let W := (D.plan Q).working
        request'.RefinesExceptAngles demand → continuation.ready demand Q →
        request'.Refines W → W.jetOrder ≤ bound → W.taylorOrder ≤ bound →
        closure W.ordinary.larger ⊆ room →
        lower ≤ W.minimumSideWeight →
        (∀ j, j ∉ request'.retainedJoins → W.maximumJoinEpsilon j ≤ angle) →
        (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) →
        EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) →
        (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) →
        (∀ e ∈ E, JointGrowth.DemandsIn e W) →
        ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
          A.Covers (D.plan Q).comparisons → A.InAngularRooms → D.carrier.Carries A →
          TerminalStripMode.familyWithin .bounded A → (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
          Blueprint.FamilyCapControl A.test → continuation.rooms.familyRoom Q ι A →
          OrdinaryTaylorControl A W.taylorOrder → (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
          ∀ O : FlagPacketResponse A seed, O.KeepsJoins →
            continuation.evaluations.accepts Q ι O.family O.evaluation →
            continuation.rooms.familyRoom Q ι O.family →
            Nonempty (OrdinaryTaylorControl O.family W.taylorOrder) → PlannedCuts (D.plan Q) O →
            (∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far) →
            (∀ L : PacketRequest m n k b, L.labels ⊆ W.labels → (∀ u ∈ L.domainUses, u ∈ W.domainUses) →
              L.derivatives ⊆ W.derivatives → (∀ t ∈ L.transitions, t ∈ W.transitions) → ∃ H : RateThreshold m,
              (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
              PacketLabelGrowthAt O.family O.evaluation L H (D.uniform_forward_anchors.growthBound L)) →
            NegativeChildrenSmallAfter (D.plan Q) request'
                (fun t => t ∈ request'.transitions ∨ t.budget ≤ 1) O lead

/-- The normalized estimate supplies the fixed-angle native reply on the
response's own zero-prefix transitions, including the band gaps. -/
theorem negativeCoreAskedAfterAtAngle_of_normalized
    (request : PacketRequest m n k b) (angle : ℝ)
    (atWords : ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))),
      ∃ (E : List (PacketRequest m n k b)) (J : ℕ) (U U₁ : Set (ComplexSpace n)) (lead side : ℝ),
        IsOpen U ∧ complexify b ∈ U ∧ IsOpen U₁ ∧ complexify b ∈ U₁ ∧ 0 ≤ lead ∧
        ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
          J ≤ words.jetOrder → J ≤ words.taylorOrder →
          ∀ {T : Set (ComplexSpace n)} (c : CoreConfiguration D S U words),
            (D.plan c.Q).working.ordinary.larger ⊆ U₁ →
            side ≤ (D.plan c.Q).working.minimumSideWeight → c.AnglesBelow angle →
            c.Demands E → c.Asked → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A →
            (∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 →
              a ∈ C.tree.children sign j π → a < 0 →
              ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
                T ⊆ (C.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain) →
            (D.plan c.Q).working.ordinary.larger ⊆ T →
            ∃ q₀ : ℕ, ∀ p : c.Point, c.PastLead lead p →
              ForwardTarget c.A (rateGapLevelThreshold m (q₀ : ℝ)) p.i p.z → c.Bound 1 p) :
    NegativeCoreAskedAfterAtAngle D S mark request angle := by
  obtain ⟨T, openT, germT, terminal⟩ := exists_terminalChildren_room C 0
  intro asked
  obtain ⟨E, J, U, U₁, lead, lower, openU, germU, openU₁, germU₁, lead0, serve⟩ := atWords asked
  refine ⟨J, E, U ∩ (U₁ ∩ T), lead, lower, openU.inter (openU₁.inter openT),
    ⟨germU, germU₁, germT⟩, lead0, ?_⟩
  intro words same inside jet taylor bound request' before retained joinGaps
  intro demand Q W refines ready working jetBound taylorBound closed side angles coefficients agree labels demands
    ι A seed covers angular carried within marked cap rooms taylorA rateGap O keepsO accepts roomsO taylorO cuts atTargets askedO
  let c : CoreConfiguration D S U words :=
    { request' := request', before := before, joinGaps := joinGaps, demand := demand, Q := Q, refines := refines,
      ready := ready, working := working, bound := bound, jetBound := jetBound, taylorBound := taylorBound,
      closed := closed.trans inter_subset_left, backstep := working.2.2.2.2.2.2.2.2.2.2.1,
      coefficients := coefficients, agree := agree, labels := labels, ι := ι, A := A, seed := seed,
      covers := covers, angular := angular, carried := carried, cap := cap, rooms := rooms, taylor := taylorA,
      rateGap := rateGap, O := O, keeps := keepsO, accepts := accepts, roomsO := roomsO, taylorO := taylorO,
      cuts := cuts, atTargets := atTargets }
  have inSideRoom : W.ordinary.larger ⊆ U₁ :=
    subset_closure.trans (closed.trans (inter_subset_right.trans inter_subset_left))
  have inTerminalRoom : W.ordinary.larger ⊆ T :=
    subset_closure.trans (closed.trans (inter_subset_right.trans inter_subset_right))
  obtain ⟨q₀, small⟩ := serve words same inside jet taylor c inSideRoom side ⟨retained, angles⟩
    demands askedO marked within terminal inTerminalRoom
  refine ⟨1, rateGapLevelThreshold m q₀, zero_le_one, rateGapLevelThreshold_commonFar A q₀, ?_⟩
  intro i t ht selected zero word hword z fringe target after
  let p : c.Point := ⟨i, t, ht, selected, zero, word, hword, z, fringe⟩
  have past : c.PastLead lead p := by
    change (A.test i).workingAnchor - W.backstep + lead ≤ z.re
    unfold familyLead at after
    linarith only [after]
  exact small p past target

/-- The constant angle pays the negative part of the ordinary bounded
angular reply, at the same lead and gap budget. -/
theorem negativeCoreAskedAfter_of_fixedAngle
    (fixed : C.tree.array.IsPositive → ZeroPrefixPruned C →
      ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
        ∃ angle, 0 < angle ∧ NegativeCoreAskedAfterAtAngle D S mark request angle) :
    NegativeCoreAskedAfter D S mark := by
  intro positive pruned request germ asked
  obtain ⟨angle, angle0, serve⟩ := fixed positive pruned request germ
  obtain ⟨J, E, room, lead, lower, opened, center, lead0, atWords⟩ := serve asked
  refine ⟨J, E, room, lead, opened, center, lead0, fun words keeps uses jet taylor => ?_⟩
  refine ⟨lower, fun bound => ⟨fun _ => angle, fun _ => angle0, fun request' same held gaps => ?_⟩⟩
  exact ⟨angle, 1, angle0, one_pos, atWords words keeps uses jet taylor bound request' same held gaps⟩

#print axioms negativeCoreAskedAfterAtAngle_of_normalized
#print axioms negativeCoreAskedAfter_of_fixedAngle

theorem UniformNegativePrefixValues.negativeCoreAskedAfterAtAngle {hm : 0 < m}
    (values : UniformNegativePrefixValues hm D S mark)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (request : PacketRequest m n k b) (germ : OrdinaryRequirementsAtGerm request) :
    ∃ angle, 0 < angle ∧ NegativeCoreAskedAfterAtAngle D S mark request angle := by
  obtain ⟨angle, angle0, atWords⟩ := values.normalized positive pruned request germ
  exact ⟨angle, angle0, negativeCoreAskedAfterAtAngle_of_normalized request angle atWords⟩

theorem negativeCoreAskedAfter_of_uniformNegativePrefixValues {hm : 0 < m}
    (values : UniformNegativePrefixValues hm D S mark) : NegativeCoreAskedAfter D S mark :=
  negativeCoreAskedAfter_of_fixedAngle fun positive pruned request germ =>
    values.negativeCoreAskedAfterAtAngle positive pruned request germ

#print axioms UniformNegativePrefixValues.negativeCoreAskedAfterAtAngle
#print axioms negativeCoreAskedAfter_of_uniformNegativePrefixValues

end Hilbert16.CleanRoom
