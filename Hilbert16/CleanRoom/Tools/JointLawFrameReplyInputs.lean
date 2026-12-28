import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedReplyClassRooms
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexInputPreparation
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexSupplyAssembly
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameContinuation
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawFrameLifts
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawReplyDemandParts
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawUniformLeftSlack
import Hilbert16.CleanRoom.Tools.JointLawZeroCoefficients
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
/-! # The ready inputs of the replies of the frame datum

The replies of a datum read, at a ready input, the working request of its plan (`ReplyInputsAt`). The frame datum makes
an input ready by paying its demand (`frameDemand`); the input raises the side weight of that demand. Its working request
refines the demand, so it has the zero labels, the fringe uses of the kept children and of the zero labels, the room
and the angles of the demand (`replyDemand`), and the finite demands of a given list. Demands of requests which agree
before the ceiling give inputs which agree before it, so their working requests have one bound of the orders and one
growth constant. The room of the demand is chosen with the words: its closure lies in a given open set about the
ordinary point, in the domains of the zero coefficients of both sides, where these agree (the two sides have one zero
germ), and
in the domains of the terminal coefficients of the kept children. So the frame datum has, beside its complex
continuation at the marks of the free paths, the inputs of its replies prepared below a ceiling, and the service of a
frame supplies these with the paths at the answers of its scalar.
Source: `03-separation.tex:91–147,1128–1166`; `04-calculus.tex:34–77,128–134,197–205,223–231,494–615`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A room inside the room of the words whose closure lies in a given open set about the ordinary point, where the zero
coefficients of both sides are defined and agree, and in the domains of the terminal coefficients of the kept children
of the transitions of the words. -/
theorem exists_replyRoom (germs : ZeroGermsAgree C) (words : PacketRequest m n k b)
    {room : Set (ComplexSpace n)} (opened : IsOpen room) (contains : complexify b ∈ room) :
    ∃ room₀ : OrdinaryRoom n b, room₀.smaller ⊆ words.ordinary.smaller ∧ room₀.larger ⊆ words.ordinary.larger ∧
      closure room₀.larger ⊆ room ∧
      (∀ z ∈ closure room₀.larger, z ∈ (C.coefficient true 0).domain ∧ z ∈ (C.coefficient false 0).domain ∧
        (C.coefficient true 0).value z = (C.coefficient false 0).value z) ∧
      ∀ z ∈ closure room₀.larger, ∀ t ∈ words.transitions, ∀ a ∈ childrenBelow C t,
        ∀ terminal : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m,
          z ∈ (C.coefficient t.sign ((PacketLabel.child t.band t.prefixValues a).terminalExponent terminal)).domain := by
  have near := inter_mem (opened.mem_nhds contains)
    (inter_mem (zeroCoefficients_eventually germs) (childDomains_eventually C words))
  obtain ⟨room₀, smaller, larger, inside⟩ := exists_roomWithin words.ordinary near
  exact ⟨room₀, smaller, larger, fun z hz => (inside hz).1, fun z hz => (inside hz).2.1, fun z hz => (inside hz).2.2⟩

/-- A number at most an angle of a request and the same angle of each request of a list is at most that angle of the
request with the demands of the list. -/
theorem le_appendFiniteDemand_angle {R : PacketRequest m n k b} {E : List (PacketRequest m n k b)} {j : Fin m} {x : ℝ}
    (base : x ≤ R.maximumJoinEpsilon j) (each : ∀ e ∈ E, x ≤ e.maximumJoinEpsilon j) :
    x ≤ (appendFiniteDemand R E).maximumJoinEpsilon j := by
  induction E with
  | nil => exact base
  | cons e rest ih =>
    change x ≤ min (e.maximumJoinEpsilon j) ((appendFiniteDemand R rest).maximumJoinEpsilon j)
    exact le_min (each e List.mem_cons_self) (ih fun e' held => each e' (List.mem_cons_of_mem _ held))

/-- A retained join of a request is retained by the request with the demands of a list. -/
theorem mem_appendFiniteDemand_joins {R : PacketRequest m n k b} {E : List (PacketRequest m n k b)} {j : Fin m}
    (held : j ∈ R.retainedJoins) : j ∈ (appendFiniteDemand R E).retainedJoins := by
  induction E with
  | nil => exact held
  | cons e rest ih =>
    change j ∈ e.retainedJoins ∪ (appendFiniteDemand R rest).retainedJoins
    exact Finset.mem_union_right _ ih

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

namespace OwnAnswers

variable {P : OwnAnswers V growth} (S : RoomService V near) (regime : PacketRegimeWitness C)
  (within : P.FirstRoomsIn S) (later : (P.trackedHistories S regime within).LaterFamilies)
  (targets : (P.trackedHistories S regime within).TargetFamilies)
  (probes : (P.trackedHistories S regime within).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
  (classes : P.ClassOrders S.ceiling)
  (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder) (atMarks : ReadsAtMarks V.carrier V.mark C)
  (main : TerminalMarksFree C.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))

/-- The ready input of the replies of the frame at a demand: the demand of the frame with a raised side weight. -/
def replyInput (demand : PacketRequest m n k b) (side : ℝ) : PacketRequest m n k b :=
  (frameDemand S regime within later targets probes order coherence classes orders atMarks main backgrounds
    demand).raiseSideWeight side

theorem replyInput_ready (demand : PacketRequest m n k b) (side : ℝ) :
    (framePreparation S regime within later targets probes order coherence classes orders atMarks main
      backgrounds).ready demand
      (replyInput S regime within later targets probes order coherence classes orders atMarks main backgrounds
        demand side) :=
  ⟨⟨(PacketRequest.growthExtension_raiseSideWeight _ side).refines, fun _ h => h, le_rfl, le_rfl⟩,
    (frameDemand_offers S regime within later targets probes order coherence classes orders atMarks main backgrounds
      demand).2.1⟩

/-- The working request of the plan of the ready input refines the demand. -/
theorem replyInput_refines (demand : PacketRequest m n k b) (side : ℝ) :
    demand.Refines (P.plan (replyInput S regime within later targets probes order coherence classes orders atMarks
      main backgrounds demand side)).working := by
  have planned := (P.plan (replyInput S regime within later targets probes order coherence classes orders atMarks main
    backgrounds demand side)).refines
  exact ((frameDemand_offers S regime within later targets probes order coherence classes orders atMarks main
    backgrounds demand).1.refines.trans (PacketRequest.growthExtension_raiseSideWeight _ side).refines).trans planned

/-- The working request of the plan of the ready input has at least the raised side weight. -/
theorem replyInput_side (demand : PacketRequest m n k b) (side : ℝ) :
    side ≤ (P.plan (replyInput S regime within later targets probes order coherence classes orders atMarks main
      backgrounds demand side)).working.minimumSideWeight := by
  have planned := (P.plan (replyInput S regime within later targets probes order coherence classes orders atMarks main
    backgrounds demand side)).refines
  exact (le_max_right _ side).trans planned.2.2.2.2.1

/-- Demands which agree before the ceiling give ready inputs which agree before it, at any side weights. -/
theorem replyInput_sameBeforeCeiling {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') (side side' : ℝ) :
    (replyInput S regime within later targets probes order coherence classes orders atMarks main backgrounds R
      side).SameBeforeCeiling
      (replyInput S regime within later targets probes order coherence classes orders atMarks main backgrounds R'
        side') :=
  let g := frameDemand_sameBeforeCeiling S regime within later targets probes order coherence classes orders atMarks
    main backgrounds h
  ⟨g.labels, g.retainedJoins, g.domainUses, g.derivatives, g.transitions, g.normalizations, g.jetOrder, g.taylorOrder,
    g.angularBufferPowers, g.safeIntervalLength, g.collarWindowConstant, g.ordinary, g.ordinaryDomainRequirements⟩

open Classical in
/-- What the working request of the plan of the ready input at the demand of the replies of a request pays: it refines
the request, with the angles of the demand, the room of the demand, the raised side weight, the fringe uses of the kept
children and of the zero labels, the zero labels and each of the finite demands of the list. -/
theorem replyInput_facts (request' : PacketRequest m n k b) {room₀ : OrdinaryRoom n b}
    (smaller : room₀.smaller ⊆ request'.ordinary.smaller) (larger : room₀.larger ⊆ request'.ordinary.larger)
    {angle : ℝ} (positive : 0 < angle) (E : List (PacketRequest m n k b)) (side : ℝ) :
    request'.RefinesExceptAngles (replyDemand C request' room₀ positive E) ∧
      request'.Refines (P.plan (replyInput S regime within later targets probes order coherence classes orders
        atMarks main backgrounds (replyDemand C request' room₀ positive E) side)).working ∧
      (∀ j, j ∉ request'.retainedJoins → (P.plan (replyInput S regime within later targets probes order coherence
        classes orders atMarks main backgrounds (replyDemand C request' room₀ positive E) side)).working.maximumJoinEpsilon
          j ≤ angle) ∧
      (P.plan (replyInput S regime within later targets probes order coherence classes orders atMarks main
        backgrounds (replyDemand C request' room₀ positive E) side)).working.ordinary.larger ⊆ room₀.larger ∧
      (∀ u ∈ childUsesBelow C request', u ∈ (P.plan (replyInput S regime within later targets probes order coherence
        classes orders atMarks main backgrounds (replyDemand C request' room₀ positive E) side)).working.domainUses) ∧
      (∀ u ∈ zeroFringeUses m, u ∈ (P.plan (replyInput S regime within later targets probes order coherence classes
        orders atMarks main backgrounds (replyDemand C request' room₀ positive E) side)).working.domainUses) ∧
      zeroLabels m ⊆ (P.plan (replyInput S regime within later targets probes order coherence classes orders atMarks
        main backgrounds (replyDemand C request' room₀ positive E) side)).working.labels ∧
      ∀ e ∈ E, e.Refines (P.plan (replyInput S regime within later targets probes order coherence classes orders
        atMarks main backgrounds (replyDemand C request' room₀ positive E) side)).working := by
  have base := appendFiniteDemand_pays (replyBase C request' room₀ positive) E
  have toW := replyInput_refines S regime within later targets probes order coherence classes orders atMarks main
    backgrounds (replyDemand C request' room₀ positive E) side
  have baseW := base.1.refines.trans toW
  have except := replyDemand_refinesExceptAngles C request' smaller larger positive E
  have angles (j : Fin m) := baseW.2.2.2.2.2.1 j
  refine ⟨except,
    (except.trans_refines toW).refines fun j => (angles j).trans (replyBase_angle_le C request' room₀ positive j),
    fun j off => (angles j).trans (replyBase_angle_off C request' room₀ positive off), baseW.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun u held => baseW.2.2.2.1 u (List.mem_append_right _ (List.mem_append_left _ held)),
    fun u held => baseW.2.2.2.1 u (List.mem_append_right _ (List.mem_append_right _ held)),
    fun x held => baseW.1 (Finset.mem_union_right _ held), fun e held => (base.2 e held).refines.trans toW⟩

/-- Ready inputs of demands which agree before the ceiling have one bound of the orders of their working requests. -/
theorem replyInput_classBound {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') (side side' : ℝ) :
    classBound S classes (replyInput S regime within later targets probes order coherence classes orders atMarks main
      backgrounds R' side') =
      classBound S classes (replyInput S regime within later targets probes order coherence classes orders atMarks main
        backgrounds R side) :=
  classBound_eq S classes (replyInput_sameBeforeCeiling S regime within later targets probes order coherence classes
    orders atMarks main backgrounds h side side')

/-- Ready inputs of demands which agree before the ceiling have working requests with one growth constant. -/
theorem replyInput_growth {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') (side side' : ℝ) :
    growth (P.plan (replyInput S regime within later targets probes order coherence classes orders atMarks main
      backgrounds R' side')).working =
      growth (P.plan (replyInput S regime within later targets probes order coherence classes orders atMarks main
        backgrounds R side)).working := by
  have g := plan_sameBeforeCeiling S classes (replyInput_sameBeforeCeiling S regime within later targets probes order
    coherence classes orders atMarks main backgrounds h side side')
  exact P.shape _ _ ⟨g.labels, g.domainUses, g.transitions, g.derivatives⟩

/-- The terms of a cleaned transition of a request are children up to its budget plus one, so their fringe uses are
among those of the kept children. -/
theorem cutTerm_childUse {R : PacketRequest m n k b} (cut : CleanupTruncations C R) {t : TransitionRequest m}
    (held : t ∈ R.transitions) (zero : t.prefixValues = 0) {a : ℝ} (term : a ∈ (cut t held zero).terms)
    (below : a < max 0 t.budget + 1) : childUse t a ∈ childUsesBelow C R :=
  childUse_mem held (((cut t held zero).exact_terms a).mp term).1 below

/-- The ready input has exactly half of each retained angle of its demand when the plan floors allow it. -/
theorem replyInput_retained_angle_eq_half (R : PacketRequest m n k b) (side : ℝ) (j : Fin m) (held : j ∈ R.retainedJoins)
    (floorR : R.maximumJoinEpsilon j ≤ P.floor R j)
    (floorW : R.maximumJoinEpsilon j ≤ P.floor (P.plan R).working j)
    (floorQ : R.maximumJoinEpsilon j ≤ P.floor
      (replyInput S regime within later targets probes order coherence classes orders atMarks main backgrounds R side) j) :
    (P.plan (replyInput S regime within later targets probes order coherence classes orders atMarks main backgrounds R side)).working.maximumJoinEpsilon j = R.maximumJoinEpsilon j / 2 := by
  let Q := replyInput S regime within later targets probes order coherence classes orders atMarks main backgrounds R side
  let W₀ := (P.plan R).working
  have w0Low : R.maximumJoinEpsilon j ≤ W₀.maximumJoinEpsilon j := P.keeps R j held floorR
  have w0Up : W₀.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j := (P.paid R).refines.2.2.2.2.2.1 j
  have w0Held : j ∈ W₀.retainedJoins := by
    change j ∈ (P.answers.working (P.first R)).retainedJoins
    rw [P.joins R]
    exact held
  have w1Low : W₀.maximumJoinEpsilon j ≤ (P.plan W₀).working.maximumJoinEpsilon j :=
    P.keeps W₀ j w0Held (w0Up.trans floorW)
  have qLow : R.maximumJoinEpsilon j / 2 ≤ Q.maximumJoinEpsilon j := by
    change R.maximumJoinEpsilon j / 2 ≤
      (appendFiniteDemand _ (frameDemands S regime within later targets probes order coherence classes orders atMarks main backgrounds R)).maximumJoinEpsilon j
    refine le_appendFiniteDemand_angle ?_ ?_
    · change R.maximumJoinEpsilon j / 2 ≤ (P.plan W₀).working.maximumJoinEpsilon j
      linarith [R.maximumJoinEpsilon_positive j]
    · intro e he
      simp only [frameDemands, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl
      · change R.maximumJoinEpsilon j / 2 ≤ W₀.maximumJoinEpsilon j
        linarith [R.maximumJoinEpsilon_positive j]
      · change R.maximumJoinEpsilon j / 2 ≤ W₀.maximumJoinEpsilon j / 2
        linarith
      · change R.maximumJoinEpsilon j / 2 ≤ W₀.maximumJoinEpsilon j
        linarith [R.maximumJoinEpsilon_positive j]
  have ready := replyInput_ready S regime within later targets probes order coherence classes orders atMarks main backgrounds R side
  obtain ⟨_, paidThin, _⟩ :=
    ((framePreparation S regime within later targets probes order coherence classes orders atMarks main backgrounds).readiness ready).2
  obtain ⟨-, -, -, half, -, -, -⟩ := frameRaisedDemand_reads paidThin.refines (P.plan Q).refines
  have qUp : Q.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j :=
    ((frameDemand_offers S regime within later targets probes order coherence classes orders atMarks main backgrounds R).1.refines.trans
      (PacketRequest.growthExtension_raiseSideWeight _ side).refines).2.2.2.2.2.1 j
  have qHeld : j ∈ Q.retainedJoins := ready.2.symm ▸ held
  have wLow : Q.maximumJoinEpsilon j ≤ (P.plan Q).working.maximumJoinEpsilon j :=
    P.keeps Q j qHeld (qUp.trans floorQ)
  change (P.plan Q).working.maximumJoinEpsilon j = _
  linarith [half j]

/-- Enlarge the requested angles only for the interpolation preparation at already retained joins. -/
private def widenRetainedAngles (R : PacketRequest m n k b) : PacketRequest m n k b := by
  classical
  exact { R with
    maximumJoinEpsilon := fun j => if j ∈ R.retainedJoins then 2 * R.maximumJoinEpsilon j else R.maximumJoinEpsilon j
    maximumJoinEpsilon_positive := fun j => by split_ifs <;> linarith [R.maximumJoinEpsilon_positive j] }

set_option maxHeartbeats 1000000 in
/-- The selected frame's ready inputs keep the full request class of the representative
working plan of each class. -/
theorem frame_preparedRetainedReplyInputsInClasses (germs : ZeroGermsAgree C)
    (continuation : RoomComplexPathSupply C ((P.trackedHistories S regime within).datum regime later targets probes order
      coherence))
    (ready : ∀ R Q, (framePreparation S regime within later targets probes order coherence classes orders atMarks main backgrounds).ready R Q → continuation.ready R Q) :
    PreparedRetainedReplyInputsInClasses ((P.trackedHistories S regime within).datum regime later targets probes order coherence)
      continuation := by
  intro request _ gaps asked J E room opened contains
  refine ⟨J, le_rfl, fun words keeps _ _ _ => ?_⟩
  obtain ⟨room₀, smaller₀, larger₀, inRoom, zeroAgree, childDomains⟩ :=
    exists_replyRoom germs words opened contains
  -- the ceiling of the retained angles: one, the angles of the demand of the words, and the floors of the classes of the
  -- demand, of its plan and of its ready input, which are fixed by the words
  let D₀ := replyDemand C words room₀ one_pos E
  let ceil : Fin m → ℝ := fun j => min 1 (min (D₀.maximumJoinEpsilon j) (min (P.floor D₀ j)
    (min (P.floor (P.plan D₀).working j) (P.floor (replyInput S regime within later targets probes order coherence classes orders atMarks main backgrounds D₀ 0) j))))
  have ceilPos (j : Fin m) : 0 < ceil j := lt_min one_pos (lt_min (D₀.maximumJoinEpsilon_positive j)
    (lt_min (P.floor_positive _ j) (lt_min (P.floor_positive _ j) (P.floor_positive _ j))))
  let Q₀ := replyInput S regime within later targets probes order coherence classes orders atMarks main backgrounds D₀ 0
  let baseRoom := (P.plan Q₀).working.ordinary
  refine ⟨(P.plan Q₀).working, classBound S classes Q₀, baseRoom.larger_open,
    baseRoom.closure_inside (subset_closure baseRoom.contains_germ), fun lower =>
    ⟨fun j => ceil j / 2, fun j => half_pos (ceilPos j),
      fun request' before below cut angle gapBudget η angle0 _ η0 terms => ?_⟩⟩
  set D := (P.trackedHistories S regime within).datum regime later targets probes order coherence with hD
  let wideRequest := widenRetainedAngles request'
  have beforeRaised : words.SameBeforeCeiling wideRequest :=
    ⟨before.labels, before.retainedJoins, before.domainUses, before.derivatives, before.transitions, before.normalizations,
      before.jetOrder, before.taylorOrder, before.angularBufferPowers, before.safeIntervalLength, before.collarWindowConstant,
      before.ordinary, before.ordinaryDomainRequirements⟩
  have same := replyDemand_sameBeforeCeiling C beforeRaised room₀ one_pos angle0 E
  have smaller : room₀.smaller ⊆ request'.ordinary.smaller := by rw [before.ordinary]; exact smaller₀
  have larger : room₀.larger ⊆ request'.ordinary.larger := by rw [before.ordinary]; exact larger₀
  set demand := replyDemand C wideRequest room₀ angle0 E with hdemand
  set g := growth (P.plan (replyInput S regime within later targets probes order coherence classes orders atMarks main backgrounds demand 0)).working with hg
  set side := max lower (2 * (g + 1) / η) with hside
  set Q := replyInput S regime within later targets probes order coherence classes orders atMarks main backgrounds demand side with hQ
  obtain ⟨except, refinesRaised, angles, inside, childUses, zeroUses, labels, members⟩ :=
    replyInput_facts S regime within later targets probes order coherence classes orders atMarks main backgrounds wideRequest smaller larger angle0 E side
  have bounds := classBound_spec S classes Q
  have fixed := replyInput_classBound S regime within later targets probes order coherence classes orders atMarks main backgrounds same 0 side
  have sideW := replyInput_side S regime within later targets probes order coherence classes orders atMarks main backgrounds demand side
  have grown := replyInput_growth S regime within later targets probes order coherence classes orders atMarks main backgrounds (PacketRequest.SameBeforeCeiling.refl demand) 0 side
  have closed : closure (D.plan Q).working.ordinary.larger ⊆ closure room₀.larger := closure_mono inside
  have cutUse (t : TransitionRequest m) (ht : t ∈ request'.transitions) (hzero : t.prefixValues = 0) (a : ℝ)
      (term : a ∈ (cut t ht hzero).terms) : childUse t a ∈ (D.plan Q).working.domainUses :=
    childUses _ (cutTerm_childUse cut ht hzero term (terms t ht hzero a term))
  have exactAngle (j : Fin m) (hj : j ∈ request'.retainedJoins) :
      (D.plan Q).working.maximumJoinEpsilon j = request'.maximumJoinEpsilon j := by
    have held : j ∈ wideRequest.retainedJoins := hj
    have doubled : wideRequest.maximumJoinEpsilon j = 2 * request'.maximumJoinEpsilon j := by
      classical
      simp only [wideRequest, widenRetainedAngles, ite_eq_left hj]
    have xc : wideRequest.maximumJoinEpsilon j ≤ ceil j := by rw [doubled]; linarith [below j hj]
    have cE : ceil j ≤ D₀.maximumJoinEpsilon j := (min_le_right _ _).trans (min_le_left _ _)
    have cD : ceil j ≤ P.floor D₀ j := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have cW : ceil j ≤ P.floor (P.plan D₀).working j :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have cQ : ceil j ≤ P.floor Q₀ j :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have onBase := replyBase_angle_on C wideRequest room₀ angle0 held
    have dLow : wideRequest.maximumJoinEpsilon j ≤ demand.maximumJoinEpsilon j :=
      le_appendFiniteDemand_angle (R := replyBase C wideRequest room₀ angle0) (E := E) onBase.ge fun e he =>
        (xc.trans cE).trans
          (((appendFiniteDemand_pays (replyBase C words room₀ one_pos) E).2 e he).refines.2.2.2.2.2.1 j)
    have dUp : demand.maximumJoinEpsilon j ≤ wideRequest.maximumJoinEpsilon j :=
      ((appendFiniteDemand_pays (replyBase C wideRequest room₀ angle0) E).1.refines.2.2.2.2.2.1 j).trans onBase.le
    have joined : j ∈ demand.retainedJoins :=
      mem_appendFiniteDemand_joins (R := replyBase C wideRequest room₀ angle0) (E := E) held
    have fD : P.floor demand = P.floor D₀ := P.floor_same _ _ same
    have fW : P.floor (P.plan demand).working = P.floor (P.plan D₀).working :=
      P.floor_same _ _ (plan_sameBeforeCeiling S classes same)
    have fQ : P.floor Q = P.floor Q₀ :=
      P.floor_same _ _ (replyInput_sameBeforeCeiling S regime within later targets probes order coherence classes
        orders atMarks main backgrounds same 0 side)
    have h := replyInput_retained_angle_eq_half S regime within later targets probes order coherence classes orders
      atMarks main backgrounds demand side j joined
      (dUp.trans (xc.trans (cD.trans (congrFun fD j).ge)))
      (dUp.trans (xc.trans (cW.trans (congrFun fW j).ge)))
      (dUp.trans (xc.trans (cQ.trans (congrFun fQ j).ge)))
    change (D.plan Q).working.maximumJoinEpsilon j = demand.maximumJoinEpsilon j / 2 at h
    linarith [le_antisymm dUp dLow]
  have retainShape {W : PacketRequest m n k b}
      (h : wideRequest.RefinesExceptAngles W) : request'.RefinesExceptAngles W :=
    ⟨h.labels, h.joins, h.words, h.uses, h.side, h.transitions, h.normalizations, h.jet, h.taylor,
      h.backstep, h.smaller, h.larger, h.named⟩
  have refines : request'.Refines (D.plan Q).working := (retainShape refinesRaised.exceptAngles).refines fun j => by
    by_cases hj : j ∈ request'.retainedJoins
    · exact (exactAngle j hj).le
    · have h := refinesRaised.2.2.2.2.2.1 j
      classical
      simpa only [wideRequest, widenRetainedAngles, if_neg hj] using h
  have quarter (j : Fin m) (hj : j ∈ request'.retainedJoins) :
      request'.maximumJoinEpsilon j / 4 ≤ (D.plan Q).working.maximumJoinEpsilon j := by
    rw [exactAngle j hj]
    linarith [request'.maximumJoinEpsilon_positive j]
  have sameWorking : (P.plan Q₀).working.SameBeforeCeiling (D.plan Q).working :=
    plan_sameBeforeCeiling S classes (replyInput_sameBeforeCeiling S regime within later targets probes order coherence
      classes orders atMarks main backgrounds same 0 side)
  refine ⟨demand, Q, sameWorking, ⟨retainShape except, ready _ _ (replyInput_ready S regime within later targets probes order coherence classes orders atMarks main backgrounds demand side), refines, bounds.1.trans fixed.le,
    bounds.2.1.trans fixed.le, ?_, closed.trans inRoom, (le_max_left _ _).trans sideW, fun j off => angles j off, quarter, ?_, ?_, ?_,
    ?_, ?_, fun sign j => labels (zeroLabel_mem sign j), fun sign j h => zeroUses _ (zeroFringeUse_mem sign j h)⟩, exactAngle⟩
  · intro t ht hzero a term _
    refine ⟨cutUse t ht hzero a term, fun terminal z hz => ?_⟩
    exact childDomains z (closed hz) t (before.transitions ▸ ht) a
      (mem_childrenBelow (((cut t ht hzero).exact_terms a).mp term).1 (terms t ht hzero a term)) terminal
  · intro e held
    have r := members e held
    exact ⟨r.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · refine ⟨(D.plan Q).working, subset_rfl, fun _ h => h, subset_rfl, fun _ h => h,
      fun t ht hzero a term _ _ => cutUse t ht hzero a term,
      fun t ht _ a term _ _ => (D.plan Q).child_use t ht a term, refines.2.2.1, ?_⟩
    have eq : D.uniform_forward_anchors.growthBound (D.plan Q).working = g := grown
    have big : 2 * (g + 1) / η ≤ (D.plan Q).working.minimumSideWeight := (le_max_right lower _).trans sideW
    rw [div_le_iff₀ η0] at big
    rw [eq]
    linarith [mul_comm (D.plan Q).working.minimumSideWeight η]
  · intro sign j
    obtain ⟨t, ht, s, band, zero, budget⟩ := gaps.before keeps before sign j
    exact ⟨t, refines.2.2.2.2.2.2.1 t ht, s, band, zero, budget, Or.inr ht⟩
  · intro sign z hz
    cases sign
    · exact (zeroAgree z (closed hz)).2.1
    · exact (zeroAgree z (closed hz)).1
  · intro z hz
    exact (zeroAgree z (closed hz)).2.2

theorem frame_preparedRetainedReplyInputsByClass (germs : ZeroGermsAgree C)
    (continuation : RoomComplexPathSupply C ((P.trackedHistories S regime within).datum regime later targets probes order
      coherence))
    (ready : ∀ R Q, (framePreparation S regime within later targets probes order coherence classes orders atMarks main backgrounds).ready R Q → continuation.ready R Q) :
    PreparedRetainedReplyInputsByClass ((P.trackedHistories S regime within).datum regime later targets probes order coherence)
      continuation :=
  (frame_preparedRetainedReplyInputsInClasses S regime within later targets probes order coherence classes orders atMarks
    main backgrounds germs continuation ready).toRoom

set_option maxHeartbeats 1000000 in
/-- The selected frame's ready inputs keep the room of the representative
working plan of each class. -/
theorem frame_preparedReplyInputsByClass (germs : ZeroGermsAgree C)
    (continuation : RoomComplexPathSupply C ((P.trackedHistories S regime within).datum regime later targets probes order
      coherence))
    (ready : ∀ R Q, (framePreparation S regime within later targets probes order coherence classes orders atMarks main backgrounds).ready R Q → continuation.ready R Q) :
    PreparedReplyInputsByClass ((P.trackedHistories S regime within).datum regime later targets probes order coherence)
      continuation :=
  (frame_preparedRetainedReplyInputsByClass S regime within later targets probes order coherence classes orders atMarks
    main backgrounds germs continuation ready).toByClass

/-- Prepared inputs on the selected frame, with the same demands and
numerical controls as the class-room preparation. -/
theorem frame_preparedReplyInputs (germs : ZeroGermsAgree C)
    (continuation : RoomComplexPathSupply C ((P.trackedHistories S regime within).datum regime later targets probes order
      coherence))
    (ready : ∀ R Q, (framePreparation S regime within later targets probes order coherence classes orders atMarks main backgrounds).ready R Q → continuation.ready R Q) :
    PreparedReplyInputsBelow ((P.trackedHistories S regime within).datum regime later targets probes order coherence)
      continuation :=
  (frame_preparedReplyInputsByClass S regime within later targets probes order coherence classes orders atMarks main
    backgrounds germs continuation ready).below

/-- The actual marked continuation keeps the working request class of each class
along with its replies on forward targets. -/
theorem frame_retainedWorkingClassContinuation
    (replies : (framePreparation S regime within later targets probes order coherence classes orders atMarks main
      backgrounds).ControlledReplies (frameRooms S regime within later targets probes order coherence)
      (frameAccepts S regime within later targets probes order coherence))
    (forward : (framePreparation S regime within later targets probes order coherence classes orders atMarks main
      backgrounds).ForwardReplies (frameRooms S regime within later targets probes order coherence)
      (frameAccepts S regime within later targets probes order coherence)) :
    let D := (P.trackedHistories S regime within).datum regime later targets probes order coherence
    ∃ paths : RoomComplexPathSupply C D, MarkedSamples V.mark paths.rooms paths.evaluations paths.ready ∧
      (ZeroGermsAgree C → PreparedRetainedReplyInputsInClasses D paths) ∧ ForwardAnswers D paths := by
  let preparation := framePreparation S regime within later targets probes order coherence classes orders atMarks main backgrounds
  have marked := frame_markedSamples S regime within later targets probes order coherence classes orders atMarks main backgrounds
  let paths := preparation.toRoomComplexPathSupply _ _ replies (preparation.sampleLifts_of_marked _ _ marked)
  exact ⟨paths, marked, fun zero => frame_preparedRetainedReplyInputsInClasses S regime within later targets probes order coherence
    classes orders atMarks main backgrounds zero paths (fun _ _ h => h), forward⟩

theorem frame_retainedClassRoomContinuation
    (replies : (framePreparation S regime within later targets probes order coherence classes orders atMarks main
      backgrounds).ControlledReplies (frameRooms S regime within later targets probes order coherence)
      (frameAccepts S regime within later targets probes order coherence))
    (forward : (framePreparation S regime within later targets probes order coherence classes orders atMarks main
      backgrounds).ForwardReplies (frameRooms S regime within later targets probes order coherence)
      (frameAccepts S regime within later targets probes order coherence)) :
    let D := (P.trackedHistories S regime within).datum regime later targets probes order coherence
    ∃ paths : RoomComplexPathSupply C D, MarkedSamples V.mark paths.rooms paths.evaluations paths.ready ∧
      (ZeroGermsAgree C → PreparedRetainedReplyInputsByClass D paths) ∧ ForwardAnswers D paths := by
  obtain ⟨paths, marked, prepared, answers⟩ := frame_retainedWorkingClassContinuation S regime within later targets
    probes order coherence classes orders atMarks main backgrounds replies forward
  exact ⟨paths, marked, fun zero => (prepared zero).toRoom, answers⟩

theorem frame_classRoomContinuation
    (replies : (framePreparation S regime within later targets probes order coherence classes orders atMarks main
      backgrounds).ControlledReplies (frameRooms S regime within later targets probes order coherence)
      (frameAccepts S regime within later targets probes order coherence))
    (forward : (framePreparation S regime within later targets probes order coherence classes orders atMarks main
      backgrounds).ForwardReplies (frameRooms S regime within later targets probes order coherence)
      (frameAccepts S regime within later targets probes order coherence)) :
    let D := (P.trackedHistories S regime within).datum regime later targets probes order coherence
    ∃ paths : RoomComplexPathSupply C D, MarkedSamples V.mark paths.rooms paths.evaluations paths.ready ∧
      (ZeroGermsAgree C → PreparedReplyInputsByClass D paths) ∧ ForwardAnswers D paths := by
  obtain ⟨paths, marked, prepared, answers⟩ := frame_retainedClassRoomContinuation S regime within later targets probes order
    coherence classes orders atMarks main backgrounds replies forward
  exact ⟨paths, marked, fun zero => (prepared zero).toByClass, answers⟩

/-- With replies of the accepted kinds, the frame datum has its complex continuation at the marks of the free paths, its
certified families start later, when the two sides have one zero germ it prepares the inputs of its replies below a
ceiling (`frame_preparedReplyInputs`), and with replies on forward targets the continuation answers on them. Source: `03-separation.tex:78–112,132–172,1128–1166,1211–1287`;
`04-calculus.tex:34–77,90–158,223–241,494–615,663–713,751–817`. -/
theorem frame_continuesAtMarks
    (replies : (framePreparation S regime within later targets probes order coherence classes orders atMarks main
      backgrounds).ControlledReplies (frameRooms S regime within later targets probes order coherence)
      (frameAccepts S regime within later targets probes order coherence))
    (forward : (framePreparation S regime within later targets probes order coherence classes orders atMarks main
      backgrounds).ForwardReplies (frameRooms S regime within later targets probes order coherence)
      (frameAccepts S regime within later targets probes order coherence)) :
    ContinuesAtMarks V ((P.trackedHistories S regime within).datum regime later targets probes order coherence) := by
  obtain ⟨paths, marked, prepared, answers⟩ := frame_classRoomContinuation S regime within later targets probes order
    coherence classes orders atMarks main backgrounds replies forward
  exact ⟨trackedHistories_starts regime later targets probes, paths, marked, fun germs => (prepared germs).below, answers⟩

#print axioms replyInput_classBound
#print axioms replyInput_growth
#print axioms cutTerm_childUse
#print axioms exists_replyRoom
#print axioms replyInput_ready
#print axioms replyInput_refines
#print axioms replyInput_side
#print axioms replyInput_sameBeforeCeiling
#print axioms replyInput_facts
#print axioms frame_preparedRetainedReplyInputsInClasses
#print axioms frame_preparedRetainedReplyInputsByClass
#print axioms frame_retainedWorkingClassContinuation
#print axioms frame_retainedClassRoomContinuation
#print axioms frame_preparedReplyInputsByClass
#print axioms frame_classRoomContinuation
#print axioms frame_preparedReplyInputs
#print axioms frame_continuesAtMarks

end OwnAnswers

/-- With a uniform left slack, the service of a frame supplies the paths at the answers of its scalar in its neighbourhood:
the tracked histories with their later families, targets and probes, and the complex continuation at the marks.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–205,1107–1166,1211–1299,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241,663–817`. -/
theorem roomServicePaths_of_slack (atMarks : ReadsAtMarks V.carrier V.mark C) (main : TerminalMarksFree C.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l)) (slack : UniformLeftSlack F b) : RoomServicePaths V :=
  fun _ S _ P inside below orders classes regime order coherence =>
    have within : P.FirstRoomsIn S := ⟨inside, below⟩
    ⟨P.trackedHistories S regime within, OwnAnswers.trackedHistories_later, OwnAnswers.trackedHistories_targets,
      OwnAnswers.trackedHistories_probesAndAims, OwnAnswers.frame_continuesAtMarks S regime within
        OwnAnswers.trackedHistories_later OwnAnswers.trackedHistories_targets OwnAnswers.trackedHistories_probesAndAims
        order coherence classes orders atMarks main backgrounds
        (OwnAnswers.frame_controlledReplies S regime within OwnAnswers.trackedHistories_later
          OwnAnswers.trackedHistories_targets OwnAnswers.trackedHistories_probesAndAims order coherence classes orders
          atMarks main backgrounds slack)
        (OwnAnswers.frame_forwardReplies S regime within OwnAnswers.trackedHistories_later
          OwnAnswers.trackedHistories_targets OwnAnswers.trackedHistories_probesAndAims order coherence classes orders
          atMarks main backgrounds slack), OwnAnswers.trackedHistories_carriedTargets⟩

/-- The service of a frame supplies the paths at the answers of its scalar in its neighbourhood: the left slack holds.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–205,1107–1166,1211–1299,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241,663–817`. -/
theorem roomServicePaths_of_marks (atMarks : ReadsAtMarks V.carrier V.mark C) (main : TerminalMarksFree C.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l)) : RoomServicePaths V :=
  roomServicePaths_of_slack atMarks main backgrounds (uniformLeftSlack F b)

#print axioms roomServicePaths_of_slack
#print axioms roomServicePaths_of_marks

end Hilbert16.CleanRoom.JointGrowth
