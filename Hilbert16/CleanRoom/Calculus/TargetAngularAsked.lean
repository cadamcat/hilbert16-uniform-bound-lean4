import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
import Hilbert16.Retest.FormalArray
/-! # The angular estimates which a request asks, below one ceiling of its retained angles

At a retained join the working angle equals the asked one, so the retained angles are served only below a positive
ceiling, fixed after the labels, uses, transitions and budgets, the room, and the derivative words and orders, and
before the angles, the side weight and the backstep. At every band the request carries a zero-prefix transition for
the gap of the band, among its items. The angular estimates which a request asks hold for its words, at every band, at
the forward targets a lead beyond the backstep of the working request; for every set of controls of the family the lead and the
constants of the estimates are fixed before the family, and only the thresholds from which they hold are chosen with the
family and the response. The finite request comes first: for every finite set of derivative words an order and one room
are fixed, the order asked by the readers of the orders of their words before the first join; for the words and orders
of each request which keeps its labels, asks only these words and has its orders at least this order, a bound of the
orders of the working requests and then one ceiling are fixed, and every request which agrees with it before the ceiling
and has its retained angles below the ceiling is answered at a working request whose orders are at most the bound and
whose larger box contains the room.
Source: `03-separation.tex:91–98,132–141,263–265`; `04-calculus.tex:34–77,128–134,223–231,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}

/-- A request asks a zero-prefix transition with a positive budget at every band, for both signs: the gaps of all bands
are among its items, fixed before its room and the ceiling of its angles.
Source: `03-separation.tex:132–141,263–265`; `04-calculus.tex:494–537,571–573`. -/
def GapTransitionsAtBands (R : PacketRequest m n k b) : Prop :=
  ∀ sign (j : Fin m), ∃ t ∈ R.transitions, t.sign = sign ∧ t.band = j ∧ t.prefixValues = 0 ∧ 0 < t.budget

/-- The gaps at every band give the gaps at the retained joins. -/
theorem GapTransitionsAtBands.joins {R : PacketRequest m n k b} (h : GapTransitionsAtBands R) :
    GapTransitionsAtJoins R :=
  fun sign j _ => h sign j

/-- A request with the transitions of one which asks the gaps at every band asks them as well. -/
theorem GapTransitionsAtBands.of_transitions {R R' : PacketRequest m n k b} (h : GapTransitionsAtBands R)
    (same : R'.transitions = R.transitions) : GapTransitionsAtBands R' := by
  intro sign j
  rw [same]
  exact h sign j

/-- A request which agrees before the ceiling with one which keeps the labels of a request asking the gaps at every
band asks them as well. -/
theorem GapTransitionsAtBands.before {R W R' : PacketRequest m n k b} (h : GapTransitionsAtBands R)
    (keeps : KeepsLabels R W) (words : W.SameBeforeCeiling R') : GapTransitionsAtBands R' :=
  h.of_transitions (words.transitions.trans keeps.2.2.2.2.1)

/-- The request with the zero-prefix transitions of budget one at every band added. -/
def _root_.Hilbert16.Blueprint.PacketRequest.withBandGapTransitions (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { R with transitions := R.transitions ++ gapTransitionList Finset.univ }

/-- The request with the added transitions asks the gap at every band. -/
theorem withBandGapTransitions_gaps (R : PacketRequest m n k b) : GapTransitionsAtBands R.withBandGapTransitions := by
  intro sign j
  refine ⟨⟨sign, j, 0, 1⟩, List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr
    (Finset.mem_univ j), ?_⟩), rfl, rfl, rfl, one_pos⟩
  cases sign <;> simp

/-- The answer of the angular estimates to one request: a demand, a prepared request and cleanup truncations whose
working request carries the estimates which the request asks, on families whose thresholds read rates and gaps only.
The demand refines the request apart from the angles: it may have wider angles. For every set of controls of the family the
leads and constants of the estimates are chosen before the reference families within these controls. The chart of the
datum carries the references on the admission request. The seeds mark the free logarithms of the literal working
readings. The response is the reply on that reading: it keeps the angle and the good contour of every
join, and it need not be admitted by the continuation.
Source: `03-separation.tex:91–101,132–141,263–265`; `04-calculus.tex:40–77,80–90,110–122,197–205,494–605`. -/
def TargetAngularAnswerAsked (C : PacketCore Tag F n b) (datum : PacketData C)
    (continuation : RoomComplexPathSupply C datum) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (request demand prepared : PacketRequest m n k b)
    (cut : CleanupTruncations C request) : Prop :=
  let W := (datum.plan prepared).working
  let reference := W.familyAdmission (datum.familyReserve prepared) (datum.familyReserve_nonnegative prepared)
  let fit := W.refines_familyAdmission (datum.familyReserve_nonnegative prepared)
  request.RefinesExceptAngles demand ∧ continuation.ready demand prepared ∧ request.Refines W ∧
  (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) ∧
  EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) ∧
  CleanupTermsFit cut W ∧
  (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) ∧
  (∀ sign (j : Fin m) (h : j.val + 1 < m),
    ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
      backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ W.domainUses) ∧
  ∀ controls : FamilyControls m, ∃ leads : AngularLeads n k,
  ∀ (ι : Type) (B : ControlledPacketTests F b reference ι),
    let tests := B.weaken fit rfl
    ∀ flag : ∀ a, PacketFlagEvaluation C (tests.test a),
    tests.Covers (datum.plan prepared).comparisons → B.WithinControls controls →
    datum.carrier.Carries B → (∀ a, (flag a).lift = mark (tests.test a).path.freeLog) →
    Blueprint.FamilyCapControl tests.test →
    continuation.rooms.familyRoom prepared ι tests → OrdinaryTaylorControl B reference.taylorOrder →
    (∀ e ∈ tests.threshold.comparisons, RateGapExpression e.1) →
    ∃ response : FlagPacketResponse tests flag, response.KeepsJoins ∧
      (∃ side : ℝ, W.minimumSideWeight ≤ side ∧
        ∀ a, (response.family.test a).geometry.sideWeight = side) ∧
      Nonempty (OrdinaryTaylorControl response.family W.taylorOrder) ∧
      (∀ a, (response.family.test a).ordinary = (tests.test a).ordinary) ∧
      (∀ a, (tests.test a).workingAnchor ≤ (response.family.test a).workingAnchor) ∧
      PlannedCuts (datum.plan prepared) response ∧
      ResponseSourceLosses response ∧
      TargetAngularPacketBoundsFrom request leads response ∧ TargetCleanedTransitionsFrom cut leads response

/-- The angular estimates below one ceiling of the retained angles: for every finite set of derivative words an order is
fixed; for the words and orders of each request which keeps the labels of a given one, asks only these words and has
its orders at least this order, a bound of the orders of the working requests and then one ceiling are fixed, and every
request which agrees with it before the ceiling and has its retained angles below the ceiling is answered at a working
request whose jet and Taylor orders are at most the bound and which keeps a quarter of each retained angle. The request
asks the gaps at every band among its items.
Source: `03-separation.tex:91–98,132–141`; `04-calculus.tex:46–77,128–134,197–205,417–429,494–605`. -/
def TargetAngularEstimatesAsked (C : PacketCore Tag F n b) (datum : PacketData C)
    (continuation : RoomComplexPathSupply C datum) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → GapTransitionsAtBands request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ J : ℕ,
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder → ∃ bound : ℕ,
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request'),
          (datum.plan prepared).working.jetOrder ≤ bound ∧ (datum.plan prepared).working.taylorOrder ≤ bound ∧
            (∀ j ∈ request'.retainedJoins,
              request'.maximumJoinEpsilon j / 4 ≤ (datum.plan prepared).working.maximumJoinEpsilon j) ∧
            TargetAngularAnswerAsked C datum continuation mark request' demand prepared cut

/-- The angular estimates keep one room and one ceiling of the retained angles after the words and orders: for every
finite set of derivative words an order and a room are fixed (every finite request can use a larger working Taylor order,
`04-calculus.tex:199–202`; its ordinary neighbourhoods may depend on it, `04-calculus.tex:34–37`); for the words and
orders of each request which keeps its labels, asks only these words and has its orders at least this order, a bound of
the orders of the working requests and then a ceiling are fixed, and every request which agrees with it before the
ceiling and has its retained angles below the ceiling is answered at a working request whose jet and Taylor orders are at
most the bound, which keeps a quarter of each retained angle and whose larger box contains the room. The request asks
the gaps at every band among its items.
Source: `03-separation.tex:91–98,132–141`; `04-calculus.tex:34–77,128–134,223–231,417–429,494–605`. -/
def TargetAngularRoomsAsked (C : PacketCore Tag F n b) (datum : PacketData C)
    (continuation : RoomComplexPathSupply C datum) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → GapTransitionsAtBands request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (room : Set (ComplexSpace n)),
    IsOpen room ∧ Blueprint.complexify b ∈ room ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder → ∃ bound : ℕ,
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request'),
          room ⊆ (datum.plan prepared).working.ordinary.larger ∧
          (datum.plan prepared).working.jetOrder ≤ bound ∧ (datum.plan prepared).working.taylorOrder ≤ bound ∧
            (∀ j ∈ request'.retainedJoins,
              request'.maximumJoinEpsilon j / 4 ≤ (datum.plan prepared).working.maximumJoinEpsilon j) ∧
            TargetAngularAnswerAsked C datum continuation mark request' demand prepared cut

/-- The estimates with one room are estimates below a ceiling. -/
theorem TargetAngularRoomsAsked.estimates {C : PacketCore Tag F n b} {datum : PacketData C}
    {continuation : RoomComplexPathSupply C datum} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (h : TargetAngularRoomsAsked C datum continuation mark) : TargetAngularEstimatesAsked C datum continuation mark := by
  intro request germ gaps asked
  obtain ⟨J, _, _, _, more⟩ := h request germ gaps asked
  refine ⟨J, fun words keeps inside jet taylor => ?_⟩
  obtain ⟨bound, ceiling, positive, answer⟩ := more words keeps inside jet taylor
  refine ⟨bound, ceiling, positive, fun request' before below => ?_⟩
  obtain ⟨demand, prepared, cut, _, held⟩ := answer request' before below
  exact ⟨demand, prepared, cut, held⟩

/-- A request which agrees before the ceiling with one which keeps the labels of a given request keeps them as well. -/
theorem KeepsLabels.before {R W R' : PacketRequest m n k b} (keeps : KeepsLabels R W) (words : W.SameBeforeCeiling R') :
    KeepsLabels R R' := by
  obtain ⟨l, r, u, d, t, nz, j, ta, a, s, c, o, odr⟩ := keeps
  refine ⟨words.labels.trans l, words.retainedJoins.trans r, words.domainUses.trans u, ?_, words.transitions.trans t,
    words.normalizations.trans nz, j.trans words.jetOrder.ge, ta.trans words.taylorOrder.ge,
    words.angularBufferPowers.trans a, words.safeIntervalLength.trans s, words.collarWindowConstant.trans c,
    words.ordinary.trans o, words.ordinaryDomainRequirements.trans odr⟩
  rw [words.derivatives]
  exact d

/-- A request which keeps the labels of one with its requirements at the germ has them as well. -/
theorem KeepsLabels.germ {R R' : PacketRequest m n k b} (keeps : KeepsLabels R R') (germ : OrdinaryRequirementsAtGerm R) :
    OrdinaryRequirementsAtGerm R' := by
  intro U hU
  rw [keeps.2.2.2.2.2.2.2.2.2.2.2.2] at hU
  exact germ U hU

/-- One answer of the angular estimates which a request asks reads the scalar at the clear points of every family of its
working request, at every band, at the targets a lead beyond the backstep of the working request. For every set of hard
constants the bound, the decay and the lead at each weight and accuracy are fixed before the family.
Source: `03-separation.tex:91–101,132–141,263–265`; `04-calculus.tex:40–77,95–109,197–205,494–605`. -/
theorem bandReads_of_answerAsked {D : PacketData K} {continuation : RoomComplexPathSupply K D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} (full : FullForwardData D)
    (R : PacketRequest m n k b) {demand prepared : PacketRequest m n k b} {cut : CleanupTruncations K R}
    (answer : TargetAngularAnswerAsked K D continuation mark R demand prepared cut) :
    let W := (D.plan prepared).working
    let reference := W.familyAdmission (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)
    let fit := W.refines_familyAdmission (D.familyReserve_nonnegative prepared)
    R.RefinesExceptAngles W ∧
      (∀ j, W.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j) ∧
      ∀ controls : FamilyControls m, ∃ (M p : ℝ) (lead : ℝ → ℝ → ℝ), 0 < M ∧ 0 < p ∧
        (∀ weight ε, 0 ≤ lead weight ε) ∧
      ∀ {ι : Type} (B : ControlledPacketTests F b reference ι),
      let A := B.weaken fit rfl
      ∀ seed : ∀ i, PacketFlagEvaluation K (A.test i), B.WithinControls controls →
        Nonempty (OrdinaryTaylorControl B reference.taylorOrder) → D.carrier.Carries B →
        (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
        (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
        ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i sign (j : Fin m), ∀ z, ClearPoint (A.test i) sign j z →
            (A.test i).workingAnchor - (W.backstep - lead weight ε) < z.re →
            ForwardTargetFrom A (W.backstep - lead weight ε) far i z →
            ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
              BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
              (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
                BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                  (seed i).lift r) := by
  classical
  obtain ⟨refines, ready, working, _, _, _, _, _, serve⟩ := answer
  intro W reference fit
  have into : R.RefinesExceptAngles W := refines.trans_refines (continuation.refines _ _ ready)
  refine ⟨into, fun j => working.2.2.2.2.2.1 j, fun hard => ?_⟩
  obtain ⟨leads, serve⟩ := serve hard
  -- one lead for the bounds and all the requested accuracies, before the family
  let lead : ℝ → ℝ → ℝ := fun weight ε => leads.lead + ((∑ w ∈ R.derivatives, leads.limitLead w ε) +
    ∑ w ∈ R.derivatives, ∑ l : Fin k, leads.freeLead w l weight ε)
  have nonneg₁ (ε : ℝ) : 0 ≤ ∑ w ∈ R.derivatives, leads.limitLead w ε :=
    Finset.sum_nonneg fun w _ => leads.limitLead_nonneg w ε
  have nonneg₂ (weight ε : ℝ) : 0 ≤ ∑ w ∈ R.derivatives, ∑ l : Fin k, leads.freeLead w l weight ε :=
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun l _ => leads.freeLead_nonneg w l weight ε
  refine ⟨leads.bound, leads.decay, lead, leads.bound_pos, leads.decay_pos,
    fun weight ε => add_nonneg leads.lead_nonneg (add_nonneg (nonneg₁ ε) (nonneg₂ weight ε)),
    ?_⟩
  intro ι B A seed hardB taylor carried marks rates weight ε hε
  have hL : lead weight ε = leads.lead + ((∑ w ∈ R.derivatives, leads.limitLead w ε) +
      ∑ w ∈ R.derivatives, ∑ l : Fin k, leads.freeLead w l weight ε) := rfl
  obtain ⟨control⟩ := taylor
  have angular := hardB.inAngularRooms
  have admission : D.Admits prepared A :=
    ⟨ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular,
      CarriedFamily.weaken carried fit (fun _ => rfl),
      PreparedBefore.ofLiteral (D.familyReserve_nonnegative prepared) B ⟨angular, carried⟩ fit⟩
  obtain ⟨O, keeps, _, _, _, _, _, _, bounds, _⟩ := serve ι B seed (full.covers prepared A) hardB carried marks A.cap_control
    (continuation.rooms.selected_angular prepared ι A admission seed) control rates
  obtain ⟨base, commonBase, starts, room, nextRoom, ordinary, converge, decay, seam⟩ := bounds
  have input (i : ι) (z : ℂ) : (O.family.test i).input z = (A.test i).input z := by
    obtain ⟨free, _, _, _, _, value⟩ := O.same_inputs i
    simp only [A, PacketTest.input, free, value]
  -- one threshold for all the requested words
  have near (word : List (ComplexDerivativeSlot (n + k))) : ∃ H : RateThreshold m, CommonFar A H ∧
      (word ∈ R.derivatives → OrdinaryDerivativeWord word →
        ∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTargetFrom A (W.backstep - leads.limitLead word ε) base i z → H.Ready (A.test i).path z.re →
          ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
            complexIndependentJet word (ordinaryCoefficientExtension (K.coefficient true 0).value)
              ((O.family.test i).input z)‖ ≤ ε) := by
    by_cases known : word ∈ R.derivatives ∧ OrdinaryDerivativeWord word
    · obtain ⟨H, common, close⟩ := converge word known.1 known.2 ε hε
      exact ⟨H, common, fun _ _ => close⟩
    · exact ⟨⟨[]⟩, CommonFar.nil (A := A), fun h₁ h₂ => (known ⟨h₁, h₂⟩).elim⟩
  have tiny (pair : List (ComplexDerivativeSlot (n + k)) × Fin k) :
      ∃ H : RateThreshold m, CommonFar A H ∧
      (pair.1 ∈ R.derivatives → EarliestFreeDerivative (F := F) pair.1 pair.2 →
        ∀ i sign (j : Fin m), j ≤ F.freeNode pair.2 → ∀ z,
          z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTargetFrom A (W.backstep - leads.freeLead pair.1 pair.2 weight ε) base i z →
          H.Ready (A.test i).path z.re →
          Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode pair.2) z.re) *
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet pair.1 z‖ ≤ ε) := by
    by_cases known : pair.1 ∈ R.derivatives ∧ EarliestFreeDerivative (F := F) pair.1 pair.2
    · obtain ⟨H, common, close⟩ := decay pair.1 known.1 pair.2 known.2 weight ε hε
      exact ⟨H, common, fun _ _ => close⟩
    · exact ⟨⟨[]⟩, CommonFar.nil (A := A), fun h₁ h₂ => (known ⟨h₁, h₂⟩).elim⟩
  choose H₁ common₁ near using near
  choose H₂ common₂ tiny using tiny
  have sum₁ (word) (mem : word ∈ R.derivatives) :
      leads.limitLead word ε ≤ ∑ w ∈ R.derivatives, leads.limitLead w ε :=
    Finset.single_le_sum (fun w _ => leads.limitLead_nonneg w ε) mem
  have sum₂ (word) (mem : word ∈ R.derivatives) (l : Fin k) :
      leads.freeLead word l weight ε ≤ ∑ w ∈ R.derivatives, ∑ l' : Fin k, leads.freeLead w l' weight ε :=
    (Finset.single_le_sum (f := fun l' => leads.freeLead word l' weight ε)
      (fun l' _ => leads.freeLead_nonneg word l' weight ε) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun w => ∑ l' : Fin k, leads.freeLead w l' weight ε)
        (fun w _ => Finset.sum_nonneg fun l' _ => leads.freeLead_nonneg w l' weight ε) mem)
  have below₁ := nonneg₁ ε
  have below₂ := nonneg₂ weight ε
  have below₀ := leads.lead_nonneg
  let words := R.derivatives.toList
  let pairs := words.flatMap fun word => (List.finRange k).map fun l => (word, l)
  let far : RateThreshold m := ⟨base.comparisons ++ (words.flatMap (fun word => (H₁ word).comparisons) ++
    pairs.flatMap (fun pair => (H₂ pair).comparisons))⟩
  refine ⟨far, ?_, fun i sign j z clear strict target => ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact commonBase e h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨word, _, mem⟩ := List.mem_flatMap.mp h
      exact common₁ word e mem
    · obtain ⟨pair, _, mem⟩ := List.mem_flatMap.mp h
      exact common₂ pair e mem
  have targetSum : ForwardTargetFrom A (W.backstep - lead weight ε) base i z :=
    ⟨target.1, target.2.1, fun e he => target.2.2 e (List.mem_append_left _ he)⟩
  have targetBase : ForwardTargetFrom A (W.backstep - leads.lead) base i z := targetSum.mono (by linarith)
  obtain ⟨here, onFringe⟩ := clear.narrow O ((starts i z targetBase).1 (by linarith)) keeps
  have tag (l : Fin m) : ((O.evaluation i).raw sign ⟨l.castSucc, 0⟩).lift = (seed i).lift sign l :=
    ((O.evaluation i).raw_lift sign l 0).trans (O.lifts i sign l)
  obtain ⟨r, read⟩ := ((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).representative_at
    (room i sign j z here targetBase) (tag j) (input i z)
  refine ⟨r, ⟨fun word mem ord => ?_, fun word mem ord => ?_, fun word mem l first later => ?_⟩, fun high => ?_⟩
  · rw [← read]
    exact ordinary word mem ord i sign j z here targetBase
  · have h := near word mem ord i sign j z here (targetSum.mono (by linarith [sum₁ word mem]))
      (fun e he => target.2.2 e (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨word, Finset.mem_toList.mpr mem, he⟩))))
    rwa [read, input] at h
  · have h := tiny (word, l) mem first i sign j later z here (targetSum.mono (by linarith [sum₂ word mem l]))
      (fun e he => target.2.2 e
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(word, l),
        List.mem_flatMap.mpr ⟨word, Finset.mem_toList.mpr mem, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩, he⟩))))
    rwa [read, ← (O.same_inputs i).2.1] at h
  · have fringe := onFringe high
    have scale : ((O.family.test i).geometry.determination sign j).scale j z =
        ((A.test i).geometry.determination sign j).scale j z := by
      simp only [A, BandDetermination.scale, O.family_logarithm i sign j z fringe.1]
    have gap (word) (mem : word ∈ R.derivatives) := seam word mem i sign j z fringe targetBase
    refine ⟨fun h => ?_, fun final word mem => ?_⟩
    · obtain ⟨r', read'⟩ := ((O.evaluation i).raw sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩).representative_at
        (nextRoom i sign j z fringe targetBase h) (tag ⟨j.val + 1, h⟩) (input i z)
      refine ⟨r', fun word mem => ?_⟩
      have h' := gap word mem
      rwa [nextZeroPrefixJet, dif_pos h, read, read', scale] at h'
    · have h' := gap word mem
      rwa [nextZeroPrefixJet, dif_neg (by omega), read, input, scale] at h'

#print axioms TargetAngularAnswerAsked
#print axioms TargetAngularEstimatesAsked
#print axioms TargetAngularRoomsAsked
#print axioms TargetAngularRoomsAsked.estimates
#print axioms KeepsLabels.before
#print axioms KeepsLabels.germ
#print axioms bandReads_of_answerAsked

end Hilbert16.CleanRoom
