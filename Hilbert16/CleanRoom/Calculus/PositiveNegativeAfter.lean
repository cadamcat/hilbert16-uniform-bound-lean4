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
import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveNegativeSubseq
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Deleted children beyond the working cut

The zero subtree estimate is read at the prescribed lead from the working cut.
The normalized remainder and the subsequent gap estimate use the same lead.
Source: `03-separation.tex:91–109,200–204,1081–1090,1211–1218`;
`04-calculus.tex:46–77,95–109,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b}

/-- The angular cleanup input with a common lead chosen before the working request. -/
def NegativeCoreAskedAfter (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  C.tree.array.IsPositive → ZeroPrefixPruned C →
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
      (room : Set (ComplexSpace n)) (lead : ℝ), IsOpen room ∧ complexify b ∈ room ∧ 0 ≤ lead ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder →
    ∃ lower : ℝ, ∀ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ angle gapBudget : ℝ, 0 < angle ∧ 0 < gapBudget ∧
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
                    (fun t => t ∈ request'.transitions ∨ t.budget ≤ gapBudget) O lead

/-- The negative rate on the target sequences beyond the chosen lead. -/
def NegativeRateBelowLastAfter (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  C.tree.array.IsPositive → ZeroPrefixPruned C → ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
      (room : Set (ComplexSpace n)) (lead : ℝ), IsOpen room ∧ complexify b ∈ room ∧ 0 ≤ lead ∧
      ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
        J ≤ words.jetOrder → J ≤ words.taylorOrder →
        ∃ c₀ θ₀ sideFloor : ℝ, 0 < c₀ ∧ 0 < θ₀ ∧
          ∀ c : CoreConfiguration D continuation room words, c.AnglesBelow θ₀ →
            sideFloor ≤ (D.plan c.Q).working.minimumSideWeight → c.Demands E → c.Asked →
            c.Marked mark → TerminalStripMode.familyWithin .bounded c.A →
            c.ChildDecayAtOn c₀ (fun p => lead ≤ familyLead c.A p.i p.z)

/-- Convert the negative rate into the normalized, budget-dependent bound at those targets. -/
theorem negativeCoreAskedAfter_of_rate {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (rate : NegativeRateBelowLastAfter D continuation mark) : NegativeCoreAskedAfter D continuation mark := by
  intro positive pruned request germ asked
  obtain ⟨T, Topen, Tgerm, fitsT⟩ := exists_terminalChildren_room C 0
  obtain ⟨J, E, room, lead, roomOpen, roomGerm, lead0, serve⟩ := rate positive pruned request germ asked
  refine ⟨J, E, room ∩ T, lead, roomOpen.inter Topen, ⟨roomGerm, Tgerm⟩, lead0, fun words keeps inside jet taylor => ?_⟩
  obtain ⟨c₀, θ₀, sideFloor, hc₀, hθ₀, decay⟩ := serve words keeps inside jet taylor
  obtain ⟨κmax, hκ⟩ := exists_kappa_bound D continuation room words
  have hθpos : 0 < min θ₀ (c₀ / (4 * (max κmax 0 + 1))) := lt_min hθ₀ (by positivity)
  refine ⟨sideFloor, fun bound => ⟨fun _ => min θ₀ (c₀ / (4 * (max κmax 0 + 1))), fun _ => hθpos,
    fun request' before retained joinGaps => ⟨min θ₀ (c₀ / (4 * (max κmax 0 + 1))), 1, hθpos, one_pos, ?_⟩⟩⟩
  intro demand Q W refines ready working jetBound taylorBound closed side angles coefficients agree labels demands ι A seed
    covers angular carried within marked cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets askedO
  let c : CoreConfiguration D continuation room words :=
    { request' := request', before := before, joinGaps := joinGaps, demand := demand, Q := Q, refines := refines,
      ready := ready, working := working, bound := bound, jetBound := jetBound, taylorBound := taylorBound,
      closed := closed.trans inter_subset_left, backstep := working.2.2.2.2.2.2.2.2.2.2.1,
      coefficients := coefficients,
      agree := agree, labels := labels, ι := ι, A := A, seed := seed, covers := covers, angular := angular,
      carried := carried, cap := cap, rooms := rooms, taylor := taylor, rateGap := rateGap, O := O,
      keeps := keepsO, accepts := accepts, roomsO := roomsO, taylorO := taylorO, cuts := cuts, atTargets := atTargets }
  have anglesC : c.AnglesBelow (min θ₀ (c₀ / (4 * (max κmax 0 + 1)))) := ⟨retained, angles⟩
  obtain ⟨q₀, bound₀⟩ := c.exists_level_of_decayAt_on positive fitsT
    (subset_closure.trans (closed.trans inter_subset_right)) hc₀ (hκ c) anglesC (min_le_right _ _)
    (decay c (anglesC.mono (min_le_left _ _)) side demands askedO marked within)
  exact ⟨1, rateGapLevelThreshold m q₀, zero_le_one, rateGapLevelThreshold_commonFar A q₀,
    fun i t ht sel zero word hword z hz target after => bound₀ ⟨i, t, ht, sel, zero, word, hword, z, hz⟩ after target⟩

#print axioms negativeCoreAskedAfter_of_rate

end Hilbert16.CleanRoom
