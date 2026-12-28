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
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBoundedCoreAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReservedCleanupAssembly
import Hilbert16.CleanRoom.Calculus.PositiveAngularAssembly
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularParts
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCleanedCut
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveCutChildren
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Bounded angular replies at the prescribed cleanup ceiling -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- The forward response supplies the canonical cleaned transitions and the
angular bounds at a common lead and at the prescribed retained ceiling.
Source: `03-separation.tex:91–147` and `04-calculus.tex:40–77,494–605`. -/
theorem cleanupAngularRepliesAt_of_boundedCoreOn (forward : ForwardContinuation D S)
    (items : PacketRequest m n k b) (asked : Finset (List (ComplexDerivativeSlot (n + k))))
    (ceiling : Fin m → ℝ) {J : ℕ} {E : List (PacketRequest m n k b)}
    {U room : Set (ComplexSpace n)} {lead lower angle : ℝ}
    (readCore : BoundedCleanupEstimatesAtOn D S mark items.withBandGapTransitions asked ceiling J E U lead lower angle)
    (inside : room ⊆ U) (lead0 : 0 ≤ lead) (angle0 : 0 < angle)
    (terminalRoom : ∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 →
      a ∈ C.tree.children sign j π → a < 2 →
      ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
        room ⊆ (C.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain)
    (R : PacketRequest m n k b) (keeps : KeepsLabels items.withBandGapTransitions R.withBandGapTransitions)
    (words : R.derivatives ⊆ asked) (jets : J ≤ R.jetOrder) (taylor : J ≤ R.taylorOrder) :
    ∀ bound : ℕ, CleanupAngularRepliesAt D S mark R E room bound lower lead ceiling := by
  intro bound request before retained joinGaps
  let cut := sourceCleanupCut C request
  obtain ⟨ηc, ηc0, cutMargin⟩ := exists_cut_margin cut
  obtain ⟨ηg, ηg0, childMargin⟩ := exists_zero_children_margin C 2
  let η := min ηc ηg
  have η0 : 0 < η := lt_min ηc0 ηg0
  refine ⟨cut, angle, 1, η, angle0, one_pos, η0, rfl, sourceCleanupCut_terms C request, ?_⟩
  intro demand Q paid
  obtain ⟨refines, ready, working, jetBound, taylorBound, fit, closed, side, angles, _, demands,
    growthUses, gapClause, coefficients, agree, labels, nextUses⟩ := paid
  let P := D.plan Q
  let W := P.working
  intro ι A seed covers angular carried within marked cap rooms taylorA rateGap
  obtain ⟨O, keepsO, accepts, roomsO, _, taylorO, ordinary, anchors, cuts, growthAll, growthIn, atTargets, losses⟩ :=
    forward demand Q ready ι A seed covers rooms taylorA rateGap
  let c : CoreConfiguration D S U R.withBandGapTransitions :=
    { request' := request, before := before, joinGaps := joinGaps, demand := demand, Q := Q, refines := refines,
      ready := ready, working := working, bound := bound, jetBound := jetBound, taylorBound := taylorBound,
      closed := closed.trans inside, backstep := working.2.2.2.2.2.2.2.2.2.2.1,
      coefficients := coefficients, agree := agree, labels := labels, ι := ι, A := A, seed := seed,
      covers := covers, angular := angular, carried := carried, cap := cap, rooms := rooms, taylor := taylorA,
      rateGap := rateGap, O := O, keeps := keepsO, accepts := accepts, roomsO := roomsO, taylorO := taylorO,
      cuts := cuts, atTargets := atTargets }
  obtain ⟨negative, inside⟩ := readCore R.withBandGapTransitions keeps words jets taylor c
    marked growthAll growthIn within demands side retained angles
  obtain ⟨L, labelsL, usesL, wordsL, transitionsL, cutUses, extraUses, wordsRead, sideRead⟩ := growthUses
  obtain ⟨HL, commonL, growth⟩ := growthIn L labelsL usesL wordsL transitionsL
  have growthReady : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i z, ForwardTarget A H i z → HL.Ready (A.test i).path z.re :=
    ⟨HL, commonL, fun _ _ target => target.2.2⟩
  have sideBound : 2 * (D.uniform_forward_anchors.growthBound L + 1) / η ≤ W.minimumSideWeight :=
    (div_le_iff₀ η0).2 (by simpa only [mul_comm W.minimumSideWeight η] using sideRead)
  have transitions : ∀ t ∈ request.transitions, t ∈ W.transitions := working.2.2.2.2.2.2.1
  have wordsW : request.derivatives ⊆ W.derivatives := working.2.2.1
  have inCut (t : TransitionRequest m) (own : t ∈ request.transitions) (ht : t ∈ W.transitions)
      (zero : t.prefixValues = 0) : (P.truncation t ht).terms ⊆ (cut t own zero).terms :=
    planned_terms_subset t ht (le_of_eq rfl)
  let gap (t : TransitionRequest m) : Prop := t ∈ request.transitions ∨ t.budget ≤ 1
  have gapTransitions : ∀ sign (j : Fin m), ∃ t, ∃ _ : t ∈ W.transitions,
      gap t ∧ t.sign = sign ∧ t.band = j ∧ t.prefixValues = 0 ∧ 0 < t.budget := by
    intro sign j
    obtain ⟨t, ht, tsign, tband, tzero, tpos, tgap⟩ := gapClause sign j
    exact ⟨t, ht, tgap.symm, tsign, tband, tzero, tpos⟩
  have belowTwo (t : TransitionRequest m) (ht : t ∈ W.transitions) (low : t.budget ≤ 1) (a : ℝ)
      (ha : a ∈ (P.truncation t ht).terms) : a < 2 := by
    have budget : max 0 t.budget ≤ 1 := max_le zero_le_one low
    linarith [P.truncation_terms t ht a ha]
  have gapFit : ∀ t (ht : t ∈ W.transitions), gap t → t.prefixValues = 0 →
      ∀ a ∈ (P.truncation t ht).terms, 0 < a →
      ∀ terminal : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m,
        closure W.ordinary.larger ⊆
          (C.coefficient t.sign ((PacketLabel.child t.band t.prefixValues a).terminalExponent terminal)).domain := by
    intro t ht selected zero a ha pos terminal
    rcases selected with own | low
    · exact (fit t own zero a (inCut t own ht zero ha) pos.le).2 terminal
    · exact closed.trans (terminalRoom t.sign t.band t.prefixValues a zero
        (((P.truncation t ht).exact_terms a).mp ha).1 (belowTwo t ht low a ha) terminal)
  have uses : ∀ t (ht : t ∈ request.transitions) (zero : t.prefixValues = 0), ∀ a ∈ (cut t ht zero).terms,
      0 ≤ a → t.band.val + 1 < m →
      (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
        L.domainUses :=
    fun t ht zero a ha nonneg next => cutUses t ht zero a ha nonneg (child_ne_last next _ a)
  have gapUses : ∀ t (ht : t ∈ W.transitions), gap t → t.prefixValues = 0 →
      ∀ a ∈ (P.truncation t ht).terms, 0 < a → t.band.val + 1 < m →
      (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
        L.domainUses := by
    intro t ht _ zero a ha pos next
    by_cases own : t ∈ request.transitions
    · exact uses t own zero a (inCut t own ht zero ha) pos.le next
    · exact extraUses t ht own a ha pos.le (child_ne_last next _ a)
  have margin : ∀ t (ht : t ∈ request.transitions) (zero : t.prefixValues = 0), ∀ a ∈ (cut t ht zero).terms,
      (0 < a → 4 * η ≤ a) ∧ (t.budget < a → t.budget + 2 * η ≤ a) := by
    intro t ht zero a ha
    obtain ⟨positive, above⟩ := cutMargin t ht zero a ha
    exact ⟨fun pos => by linarith [positive pos, min_le_left ηc ηg],
      fun excess => by linarith [above excess, min_le_left ηc ηg]⟩
  have gapMargin : ∀ t (ht : t ∈ W.transitions), gap t → t.prefixValues = 0 →
      ∀ a ∈ (P.truncation t ht).terms, 0 < a → 4 * η ≤ a := by
    intro t ht selected zero a ha pos
    rcases selected with own | low
    · exact (margin t own zero a (inCut t own ht zero ha)).1 pos
    · have child : a ∈ C.tree.children t.sign t.band 0 := by
        simpa only [zero] using (((P.truncation t ht).exact_terms a).mp ha).1
      linarith [childMargin t.sign t.band a child pos (belowTwo t ht low a ha).le, min_le_right ηc ηg]
  obtain ⟨cleaned, gaps⟩ := cleanedTransitions_and_gapsAfter O cuts cut transitions
    (fun t ht zero => inCut t ht (transitions t ht) zero) fit wordsW labels
    nextUses coefficients agree atTargets gap gapTransitions gapFit lead0
    (negative.mono fun _ selected => selected.elim Or.inl id)
    growth growthReady wordsRead uses gapUses η0 margin gapMargin sideBound
  obtain ⟨jetsInside, limitsInside, decayInside⟩ := inside gaps
  have presence := zeroPrefixPresence_of_reply O atTargets labels nextUses
  have past (i : ι) (z : ℂ) (h : max 0 lead ≤ familyLead A i z) : lead ≤ familyLead A i z := by
    simpa only [max_eq_right lead0] using h
  have pastAccuracy (ℓ : AngularAccuracyLead (some lead)) (i : ι) (z : ℂ)
      (h : max 0 (AngularAccuracyLead.value (some lead) ℓ) ≤ familyLead A i z) :
      lead ≤ familyLead A i z :=
    past i z h
  have jetsOutside := zeroPrefixJetBounds_of_insideOn O jetsInside gaps past presence (coefficients true)
  have limits := zeroPrefixJetLimits_of_insideUsingOn O limitsInside gaps pastAccuracy presence
  have decay := zeroPrefixFreeDecay_of_insideUsingOn O decayInside gaps pastAccuracy presence
  have bounds := targetAngularPacketBounds_of_partsUsingOn presence jetsOutside limits decay gaps past
  obtain ⟨p, large, inRooms⟩ := angular
  refine ⟨O, keepsO, ⟨p.side, large, fun i => (O.side_weight i).trans (inRooms i).2.1⟩,
    taylorO, ordinary, anchors, cuts, losses, ?_, cleaned⟩
  change TargetAngularPacketBoundsAfter request lead O (some lead)
  simpa only [Option.map_some, max_eq_right lead0] using bounds

/-- Choose a smaller ordinary room also fitting the additional gap
children and serve the bounded angular replies on that room. -/
theorem cleanupAngularRepliesAt_of_boundedCore (forward : ForwardContinuation D S)
    (items : PacketRequest m n k b) (asked : Finset (List (ComplexDerivativeSlot (n + k))))
    (ceiling : Fin m → ℝ) (core : BoundedCleanupEstimatesAt D S mark items.withBandGapTransitions asked ceiling) :
    ∃ (J : ℕ) (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)) (lead : ℝ),
      IsOpen room ∧ complexify b ∈ room ∧ 0 ≤ lead ∧
      ∀ R : PacketRequest m n k b, KeepsLabels items.withBandGapTransitions R.withBandGapTransitions →
        R.derivatives ⊆ asked → J ≤ R.jetOrder → J ≤ R.taylorOrder →
        ∃ lower : ℝ, ∀ bound : ℕ, CleanupAngularRepliesAt D S mark R E room bound lower lead ceiling := by
  obtain ⟨J, E, U, lead, lower, angle, openU, centreU, lead0, angle0, readCore⟩ := core
  obtain ⟨T, openT, centreT, terminalRoom⟩ := exists_terminalChildren_room C 2
  refine ⟨J, E, U ∩ T, lead, openU.inter openT, ⟨centreU, centreT⟩, lead0, fun R keeps words jets taylor =>
    ⟨lower, cleanupAngularRepliesAt_of_boundedCoreOn forward items asked ceiling readCore inter_subset_left
      lead0 angle0 (fun sign j π a zero child below leaf =>
        inter_subset_right.trans (terminalRoom sign j π a zero child below leaf)) R keeps words jets taylor⟩⟩

#print axioms cleanupAngularRepliesAt_of_boundedCoreOn
#print axioms cleanupAngularRepliesAt_of_boundedCore

end Hilbert16.CleanRoom.PositiveAnalytic
