import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.AskedAllBands
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.Retest.FormalArray
/-! # The angular estimates for every bound of the orders, from the asked estimates

The asked estimates (`TargetAngularEstimatesAsked`) answer the requests which keep the labels of a request asking the gaps
at every band, ask only a given finite set of words and have their orders at least an order fixed by the words. A request
below a bound `T` of the orders is answered through the request raised to that order with the gaps at every band added
(`PacketRequest.raisedWithGaps`): it refines the raised request with the same words, so an answer of the raised request,
with its cuts restricted to the transitions of the request, answers the request (`TargetAngularAnswerAsked.of_refines`).
The words of length at most `T` are finitely many, and with them the data of words and orders below `T`, so one ceiling
serves all of them (`ceiling_upTo`). This gives the estimates for every bound of the orders with working requests which
refine the request (`targetAngularEstimatesUpToRefined_of_asked`).
Source: `03-separation.tex:91–98,132–141`; `04-calculus.tex:40–77,128–134,197–205,417–429,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A request which refines a second one refines, apart from the angles, every request which the second one refines
apart from the angles. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.RefinesExceptAngles.of_refines {A B C : PacketRequest m n k b}
    (h : A.Refines B) (next : B.RefinesExceptAngles C) : A.RefinesExceptAngles C :=
  let g := h.exceptAngles
  ⟨g.labels.trans next.labels, g.joins.trans next.joins, g.words.trans next.words,
    fun u hu => next.uses u (g.uses u hu), g.side.trans next.side, fun t ht => next.transitions t (g.transitions t ht),
    g.normalizations.trans next.normalizations, g.jet.trans next.jet, g.taylor.trans next.taylor,
    g.backstep.trans next.backstep, next.smaller.trans g.smaller, next.larger.trans g.larger,
    fun U hU => next.named U (g.named U hU)⟩

/-- The estimates which a request asks of a response are asked by every request with fewer words. -/
theorem TargetAngularPacketBoundsFrom.of_words {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {tests : ControlledPacketTests F b R ι} {flags : ∀ i, PacketFlagEvaluation C (tests.test i)}
    {O : FlagPacketResponse tests flags} {asked asked' : PacketRequest m n k b} {leads : AngularLeads n k}
    (words : asked'.derivatives ⊆ asked.derivatives) (h : TargetAngularPacketBoundsFrom asked leads O) :
    TargetAngularPacketBoundsFrom asked' leads O := by
  obtain ⟨far, common, ready, domains, next, bounds, limits, free, fringe⟩ := h
  exact ⟨far, common, ready, domains, next, fun word hw => bounds word (words hw),
    fun word hw => limits word (words hw), fun word hw => free word (words hw), fun word hw => fringe word (words hw)⟩

/-- The cuts of a request restricted to the transitions of a request with fewer transitions. -/
def CleanupTruncations.restrict {C : PacketCore Tag F n b} {R R' : PacketRequest m n k b}
    (transitions : ∀ t ∈ R'.transitions, t ∈ R.transitions) (cut : CleanupTruncations C R) :
    CleanupTruncations C R' :=
  fun t ht hzero => cut t (transitions t ht) hzero

/-- The cleaned transitions of the cuts of a request hold for the restricted cuts of a request with fewer transitions
and fewer words. -/
theorem TargetCleanedTransitionsFrom.restrict {C : PacketCore Tag F n b} {R R' W : PacketRequest m n k b}
    {cut : CleanupTruncations C R} {leads : AngularLeads n k} {ι : Type} {tests : ControlledPacketTests F b W ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} {O : FlagPacketResponse tests flags}
    (transitions : ∀ t ∈ R'.transitions, t ∈ R.transitions) (words : R'.derivatives ⊆ R.derivatives)
    (h : TargetCleanedTransitionsFrom cut leads O) :
    TargetCleanedTransitionsFrom (cut.restrict transitions) leads O := by
  obtain ⟨far, common, ready, cleaned⟩ := h
  refine ⟨far, common, ready, fun t ht hzero i => ?_⟩
  obtain ⟨V, bound⟩ := cleaned t (transitions t ht) hzero i
  exact ⟨V, fun word hw z hz => bound word (words hw) z hz⟩

/-- An answer of a request answers every request which refines it with fewer words and transitions, with the cuts
restricted to its transitions. -/
theorem TargetAngularAnswerAsked.of_refines {C : PacketCore Tag F n b} {datum : PacketData C}
    {continuation : RoomComplexPathSupply C datum} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    {R R' demand prepared : PacketRequest m n k b} {cut : CleanupTruncations C R}
    (into : R'.Refines R) (transitions : ∀ t ∈ R'.transitions, t ∈ R.transitions)
    (h : TargetAngularAnswerAsked C datum continuation mark R demand prepared cut) :
    TargetAngularAnswerAsked C datum continuation mark R' demand prepared (cut.restrict transitions) := by
  obtain ⟨refines, ready, working, coefficients, agree, fit, labels, uses, serve⟩ := h
  refine ⟨PacketRequest.RefinesExceptAngles.of_refines into refines, ready, into.trans working, coefficients, agree,
    fun t ht hzero a ha nonneg => fit t (transitions t ht) hzero a ha nonneg, labels, uses, fun controls => ?_⟩
  obtain ⟨leads, answer⟩ := serve controls
  refine ⟨leads, ?_⟩
  intro ι B tests flag covers within carried marks cap rooms taylor rateGap
  obtain ⟨response, keeps, side, taylorO, ordinary, anchors, cuts, losses, bounds, cleaned⟩ :=
    answer ι B flag covers within carried marks cap rooms taylor rateGap
  exact ⟨response, keeps, side, taylorO, ordinary, anchors, cuts, losses, bounds.of_words into.2.2.1,
    cleaned.restrict transitions into.2.2.1⟩

/-- The request raised to an order, with the zero-prefix transitions of budget one at every band added. -/
def _root_.Hilbert16.Blueprint.PacketRequest.raisedWithGaps (R : PacketRequest m n k b) (J : ℕ) :
    PacketRequest m n k b :=
  { R.withBandGapTransitions with jetOrder := max J R.jetOrder, taylorOrder := max J R.taylorOrder }

/-- A request refines its raised request. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.refines_raisedWithGaps (R : PacketRequest m n k b) (J : ℕ) :
    R.Refines (R.raisedWithGaps J) :=
  ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => List.mem_append_left _ h, Subset.rfl, le_max_right _ _, le_max_right _ _, le_rfl, Subset.rfl,
    Subset.rfl, fun _ h => h⟩

/-- The transitions of a request are among those of its raised request. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.transitions_raisedWithGaps (R : PacketRequest m n k b) (J : ℕ) :
    ∀ t ∈ R.transitions, t ∈ (R.raisedWithGaps J).transitions :=
  fun _ h => List.mem_append_left _ h

/-- The raised request of one which keeps the labels of a request keeps the labels of the request with the gaps at
every band. -/
theorem KeepsLabels.raisedWithGaps {R W : PacketRequest m n k b} (h : KeepsLabels R W) (J : ℕ) :
    KeepsLabels R.withBandGapTransitions (W.raisedWithGaps J) := by
  obtain ⟨l, j, u, d, t, nz, jet, taylor, a, s, c, o, odr⟩ := h
  refine ⟨l, j, u, d, ?_, nz, jet.trans (le_max_right _ _), taylor.trans (le_max_right _ _), a, s, c, o, odr⟩
  show W.transitions ++ _ = R.transitions ++ _
  rw [t]

/-- Requests which agree before the ceiling have raised requests which agree before the ceiling. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.SameBeforeCeiling.raisedWithGaps {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') (J : ℕ) : (R.raisedWithGaps J).SameBeforeCeiling (R'.raisedWithGaps J) := by
  refine ⟨h.labels, h.retainedJoins, h.domainUses, h.derivatives, ?_, h.normalizations, ?_, ?_, h.angularBufferPowers,
    h.safeIntervalLength, h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩
  · show R'.transitions ++ _ = R.transitions ++ _
    rw [h.transitions]
  · show max J R'.jetOrder = max J R.jetOrder
    rw [h.jetOrder]
  · show max J R'.taylorOrder = max J R.taylorOrder
    rw [h.taylorOrder]

/-- The angular estimates below one ceiling for every bound of the orders, answered at working requests which refine
the request: `TargetAngularEstimatesUpTo` with the orders of the working request below the bound and a quarter of each
retained angle kept, without asking that it keep the backstep of the request (the answers refine the request, so its
backstep is at least that of the request).
Source: `03-separation.tex:91–98,132–141`; `04-calculus.tex:40–77,103–109,128–134,197–205,417–429,494–605`. -/
def TargetAngularEstimatesUpToRefined (C : PacketCore Tag F n b) (datum : PacketData C)
    (continuation : RoomComplexPathSupply C datum) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → ∀ T : ℕ,
    ∃ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, KeepsLabels request request' → request'.OrdersBelow T →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request'),
          (datum.plan prepared).working.jetOrder ≤ bound ∧ (datum.plan prepared).working.taylorOrder ≤ bound ∧
            (∀ j ∈ request'.retainedJoins,
              request'.maximumJoinEpsilon j / 4 ≤ (datum.plan prepared).working.maximumJoinEpsilon j) ∧
            TargetAngularAnswerAll C datum continuation mark request' demand prepared cut

/-- The asked estimates give the estimates for every bound of the orders at working requests which refine the request:
the request of the bound is answered through its raised request, with the order of the asked estimates and the gaps at
every band, and one ceiling serves the finitely many data of words and orders below the bound.
Source: `03-separation.tex:91–98,132–141`; `04-calculus.tex:40–77,128–134,197–205,417–429,494–605`. -/
theorem targetAngularEstimatesUpToRefined_of_asked {C : PacketCore Tag F n b} {datum : PacketData C}
    {continuation : RoomComplexPathSupply C datum} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (asked : TargetAngularEstimatesAsked C datum continuation mark) :
    TargetAngularEstimatesUpToRefined C datum continuation mark := by
  classical
  intro request germ T
  obtain ⟨J, more⟩ := asked request.withBandGapTransitions germ (withBandGapTransitions_gaps request)
    (Hilbert16.OrdinaryPacketPackages.wordsUpTo (n := n) (k := k) T)
  let Φ : ℕ → PacketRequest m n k b → Prop := fun bound R' => R'.OrdersBelow T →
    ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C R'),
      (datum.plan prepared).working.jetOrder ≤ bound ∧ (datum.plan prepared).working.taylorOrder ≤ bound ∧
        (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j / 4 ≤ (datum.plan prepared).working.maximumJoinEpsilon j) ∧
        TargetAngularAnswerAll C datum continuation mark R' demand prepared cut
  have mono : ∀ a a' R', a ≤ a' → Φ a R' → Φ a' R' := by
    intro a a' R' le h below
    obtain ⟨demand, prepared, cut, jet, taylor, quarter, answer⟩ := h below
    exact ⟨demand, prepared, cut, jet.trans le, taylor.trans le, quarter, answer⟩
  have ceilings : ∀ words : PacketRequest m n k b, KeepsLabels request words → ∃ bound : ℕ, ∃ ceiling : Fin m → ℝ,
      (∀ j, 0 < ceiling j) ∧ ∀ R' : PacketRequest m n k b, words.SameBeforeCeiling R' →
        (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) → Φ bound R' := by
    intro words keeps
    by_cases low : words.OrdersBelow T
    · have inside : (words.raisedWithGaps J).derivatives ⊆ Hilbert16.OrdinaryPacketPackages.wordsUpTo T :=
        fun word hw => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr (low.2.2 word hw)
      obtain ⟨bound, ceiling, positive, answer⟩ := more (words.raisedWithGaps J) (keeps.raisedWithGaps J) inside
        (le_max_left _ _) (le_max_left _ _)
      refine ⟨bound, ceiling, positive, fun R' same small _ => ?_⟩
      obtain ⟨demand, prepared, cut, jet, taylor, quarter, held⟩ :=
        answer (R'.raisedWithGaps J) (same.raisedWithGaps J) small
      exact ⟨demand, prepared, cut.restrict (R'.transitions_raisedWithGaps J), jet, taylor, quarter,
        held.of_refines (R'.refines_raisedWithGaps J) (R'.transitions_raisedWithGaps J)⟩
    · refine ⟨0, fun _ => 1, fun _ => one_pos, fun R' same _ below => absurd ?_ low⟩
      refine ⟨?_, ?_, fun word hw => below.2.2 word ?_⟩
      · rw [← same.jetOrder]; exact below.1
      · rw [← same.taylorOrder]; exact below.2.1
      · rw [same.derivatives]; exact hw
  obtain ⟨bound, ceiling, positive, held⟩ := ceiling_upTo Φ mono ceilings T
  exact ⟨bound, ceiling, positive, fun R' keeps below small _ => held R' keeps below small below⟩

#print axioms Hilbert16.Blueprint.PacketRequest.RefinesExceptAngles.of_refines
#print axioms TargetAngularPacketBoundsFrom.of_words
#print axioms CleanupTruncations.restrict
#print axioms TargetCleanedTransitionsFrom.restrict
#print axioms TargetAngularAnswerAsked.of_refines
#print axioms Hilbert16.Blueprint.PacketRequest.raisedWithGaps
#print axioms Hilbert16.Blueprint.PacketRequest.refines_raisedWithGaps
#print axioms KeepsLabels.raisedWithGaps
#print axioms Hilbert16.Blueprint.PacketRequest.SameBeforeCeiling.raisedWithGaps
#print axioms TargetAngularEstimatesUpToRefined
#print axioms targetAngularEstimatesUpToRefined_of_asked

end Hilbert16.CleanRoom
