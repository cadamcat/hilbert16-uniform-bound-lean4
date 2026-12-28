import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawOuterRoom
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRebaseOnPreparedReply
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.CleanRoom.Tools.JointLawZeroCoefficients
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.RequestRooms.AngularRooms
/-! # Packet data of a frame from the answers of its own scalar

A frame whose core is a member of a list with answered requests has plans, replies and growth constants from the
answers. Packet data over the served chart need in addition the paths: histories which continue on the same path, the
families through given targets, the later families in the kept ordinary room, and the complex lifts. These are stated
here as separate properties of the chart, and packet data are assembled from them. The paths are asked of a service of the
chart with one neighbourhood of the ordinary point for all finite requests.
Source: `02-flags.tex:288–407,429–487,597–617,659–697`; `03-separation.tex:78–205,1107–1166,1211–1299,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241,288–304,663–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply Hilbert16.FramePolynomial
open scoped Topology

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-! ### Plans from the answers -/

variable {V : ServedChart C} {growth : PacketRequest m n k b → ℝ}

/-- One answer for each finite request of the scalar of the frame. Below a floor of the class of the request, which
depends only on the data before the ceiling, the answer keeps the retained angles of the request.
Source: `03-separation.tex:91–112,132–172`; `04-calculus.tex:34–77`. -/
structure OwnAnswers (V : ServedChart C) (growth : PacketRequest m n k b → ℝ) where
  answers : ScalarAnswers V.carrier C growth
  shape : ∀ P Q, P.SameGrowthShape Q → growth P = growth Q
  first : PacketRequest m n k b → answers.Answer
  paid : ∀ R, PaysFiniteRequest R (answers.working (first R))
  joins : ∀ R, (answers.working (first R)).retainedJoins = R.retainedJoins
  floor : PacketRequest m n k b → Fin m → ℝ
  floor_positive : ∀ R j, 0 < floor R j
  floor_same : ∀ R R', R.SameBeforeCeiling R' → floor R' = floor R
  keeps : ∀ R, ∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j ≤ floor R j →
    R.maximumJoinEpsilon j ≤ (answers.working (first R)).maximumJoinEpsilon j

namespace OwnAnswers

variable (P : OwnAnswers V growth)

/-- The plan at the chosen answer. -/
def plan (R : PacketRequest m n k b) : PlannedPacketRequest C R := (P.answers.cuts (P.first R)).plan (P.paid R)

theorem replies : CarriedPlannedReplies V.carrier P.plan growth := by
  intro R ι A held seed
  obtain ⟨O, family, cuts, grows, far, common, targets, losses⟩ := P.answers.reply (P.first R) ι A held.1 held.2 seed
  exact ⟨O, cuts, O.keepsJoins_of_family_eq family, fun L ext => grows L (ext.refines.trans (P.plan R).refines), far, common, targets, losses⟩

/-- The replies of the plans grow at every request below the working request of the plan. -/
theorem forwardReplies : CarriedForwardReplies V.carrier P.plan growth := by
  intro R ι A held seed
  obtain ⟨O, family, cuts, grows, far, common, targets, losses⟩ := P.answers.reply (P.first R) ι A held.1 held.2 seed
  exact ⟨O, cuts, O.keepsJoins_of_family_eq family, grows, far, common, targets, losses⟩

theorem plan_rates (R : PacketRequest m n k b) : PlanRateGap (P.plan R).toQuantitativePacketPlan :=
  fun _ here => (List.not_mem_nil here).elim

/-- The first answers lie below the ceiling of one bound of their orders, and the bound depends only on the data of the
request before the ceiling; so do the working requests of the first answers before the ceiling.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,494–537`. -/
def ClassOrders (ceiling : ℕ → Fin m → ℝ) : Prop :=
  ∃ T : PacketRequest m n k b → ℕ, (∀ R R', R.SameBeforeCeiling R' → T R' = T R) ∧
    (∀ R, (P.answers.working (P.first R)).jetOrder ≤ T R ∧ (P.answers.working (P.first R)).taylorOrder ≤ T R ∧
      ∀ j, (P.answers.working (P.first R)).maximumJoinEpsilon j ≤ ceiling (T R) j) ∧
    ∀ R R', R.SameBeforeCeiling R' →
      (P.answers.working (P.first R)).SameBeforeCeiling (P.answers.working (P.first R'))

/-! ### The paths of the chart -/

/-- The histories of the frame at its answers. Every state continues on its own path at a later request, with its
retained joins and inside its old collars. The paths of the states follow the explicit rules down to the cuts of their
tests (`02-flags.tex:286–336`). Source: `02-flags.tex:288–336`; `03-separation.tex:78–112,147–148,203–204,1107–1115`;
`04-calculus.tex:34–77`. -/
structure Histories where
  supply : PacketAvailability C P.plan
  labels : AvailabilityLabelGrowth supply growth
  carried : ∀ h, ExplicitRulesTo ((supply.state h).family.test ()).path
      (((supply.state h).family.test ()).workingAnchor - (supply.state h).request.backstep) ∧
    ((supply.state h).family.test ()).geometry.sidePower ≤ V.power ∧
    ∀ t : ℝ, ((supply.state h).family.test ()).workingAnchor - (supply.state h).request.backstep < t →
      Fin.append (((supply.state h).family.test ()).ordinary.real_reference t)
          (fun j => (Complex.exp (((supply.state h).family.test ()).path.freeLog t j)).re) ∈ V.carrier.room ∧
        ((supply.state h).family.test ()).path.referenceBackground t = V.carrier.background
          (Fin.append (((supply.state h).family.test ()).ordinary.real_reference t)
            fun j => (Complex.exp (((supply.state h).family.test ()).path.freeLog t j)).re)
  rate : ℝ
  rate_positive : 0 < rate
  certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily supply rate R → Prop
  certified_background : CertifiedBackground certified
  certified_background_later : ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily supply rate R), certified R S →
    ∀ Q : PacketRequest m n k b, LaterRequestExtension R Q → HeldDemandsKept R Q →
      OrdinaryRoomFits C (R.withRoom Q.ordinary) Q → BackgroundRoomFits C (R.withRoom Q.ordinary) Q
  certified_growth : ∀ R S, certified R S → S.LabelGrowth growth

variable {P}

/-- The later families of a certified family: in the kept ordinary room, on the same paths, with angular rooms inside
the old ones, for all sufficiently large common shifts.
Source: `03-separation.tex:91–112,1211–1287,1335–1354`; `04-calculus.tex:46–77,288–304`. -/
def Histories.LaterFamilies (H : P.Histories) : Prop :=
  RebaseWithRoomInclusions H.supply H.rate growth H.certified True

/-- The families through given targets, inside an affine subspace which contains them.
Source: `02-flags.tex:366–407`; `03-separation.tex:78–112,1211–1287,1335–1381`; `04-calculus.tex:34–77,704–794`. -/
def Histories.TargetFamilies (H : P.Histories) : Prop :=
  ∀ (d : ℕ) (M : Fin d → Fin n → ℝ) (R : PacketRequest m n k b) (T : PacketTargets C (P.plan R).working),
    (∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) →
    ∃ I : IndependentAnchorTests T (P.plan R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧ (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧ Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q j u, (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog j u ≤ H.rate * (I.family.test q).path.rate j u) ∧
      (∀ L, L.GrowthExtension R → PacketLabelGrowth I.family I.evaluation L (growth L)) ∧
      ∃ history : ℕ → H.supply.History, ∀ q,
        (H.supply.state (history q)).request = (P.plan R).working ∧
        HEq ((H.supply.state (history q)).family.test ()) (I.family.test q) ∧
        ((H.supply.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ L, L.GrowthExtension R →
          PacketLabelGrowth (H.supply.state (history q)).family (H.supply.state (history q)).evaluation L (growth L)

/-- The anchor families through given targets, carried by the chart, on histories of the supply.
Source: `03-separation.tex:78–112,1335–1392`. -/
def Histories.CarriedTargets (H : P.Histories) : Prop :=
  ∀ (R : PacketRequest m n k b) (T : PacketTargets C (P.plan R).working),
    ∃ I : IndependentAnchorTests T (P.plan R).comparisons, V.carrier.Carries I.family ∧
      ∃ history : ℕ → H.supply.History, ∀ q,
        (H.supply.state (history q)).request = (P.plan R).working ∧
        HEq ((H.supply.state (history q)).family.test ()) (I.family.test q) ∧
        ((H.supply.state (history q)).evaluation ()).lift = (I.evaluation q).lift

/-- The probe families and the families aimed at a later point of their path.
Source: `02-flags.tex:288–336,429–487`; `03-separation.tex:1131–1166,1288–1299`; `04-calculus.tex:46–77,704–794`. -/
def Histories.ProbesAndAims (H : P.Histories) : Prop :=
  (∀ K : Set (ComplexSpace n), IsCompact K → K ∈ 𝓝 (fun j => (b j : ℂ)) →
    CertifiedRequestProbeGrowthClause H.supply H.rate growth H.certified K) ∧
  CertifiedAimedGrowthClause H.supply H.rate growth H.certified

/-- The production of the frame. -/
def Histories.production (H : P.Histories) (regime : PacketRegimeWitness C) (later : H.LaterFamilies)
    (targets : H.TargetFamilies) (probes : H.ProbesAndAims) : UniformForwardAnchorProduction C P.plan H.supply where
  targets _ := regime.targets_nonempty _
  growthBound := growth
  growthBound_sameShape := P.shape
  rateConstant := H.rate
  rateConstant_positive := H.rate_positive
  produce R T := by
    obtain ⟨I, _, _, bounds, geometry, forward, rate, grows, history, read⟩ :=
      targets 0 Fin.elim0 R T fun _ j => Fin.elim0 j
    exact ⟨I, bounds, geometry, forward, rate, grows, history, read⟩
  next_growth := H.labels.next
  subspace_produce := targets
  certified := H.certified
  certified_background := H.certified_background
  certified_background_later := H.certified_background_later
  certified_growth := H.certified_growth
  forward_families := by
    have clause : CertifiedRebaseClause H.supply H.rate growth H.certified := RebaseWithRoomInclusions.clause later
    exact ⟨CertifiedRebaseClause.toCertifiedSuccessorGrowthClause H.supply _ growth H.certified clause,
      probes.1, probes.2, clause⟩

/-- The packet data of the frame on its histories. -/
def Histories.datum (H : P.Histories) (regime : PacketRegimeWitness C) (later : H.LaterFamilies)
    (targets : H.TargetFamilies) (probes : H.ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan) :
    PacketData C :=
  packetDatumOnCarriedHistories V.carrier regime P.plan (fun R => P.answers.ordinary (P.first R)) order coherence H.supply
    (H.production regime later targets probes) growth rfl P.replies

/-- The complex continuation of a datum answers on forward targets of families whose thresholds read rates and gaps
only: at every ready input such a family in the rooms with Taylor control has an admitted response in the rooms which
keeps the joins of the family, with a threshold read on rates and gaps only, Taylor control, the ordinary tests and
later anchors of the family and the planned cuts; it grows at the constants of the datum with thresholds read on rates
and gaps only, at every growth extension and at every request whose labels, uses, derivative words and transitions the
working request asks; it is started and ready at the forward targets of one common far threshold and absorbs its source
losses.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:40–77,101–122,228–231,288–310`. -/
def _root_.Hilbert16.CleanRoom.JointGrowth.ForwardAnswers (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) : Prop :=
  ∀ R Q, continuation.ready R Q → ∀ (ι : Type) (A : ControlledPacketTests F b (D.plan Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
    A.Covers (D.plan Q).comparisons → continuation.rooms.familyRoom Q ι A →
    OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
    (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
    ∃ response : FlagPacketResponse A seed, response.KeepsJoins ∧
      continuation.evaluations.accepts Q ι response.family response.evaluation ∧
      continuation.rooms.familyRoom Q ι response.family ∧
      (∀ e ∈ response.family.threshold.comparisons, RateGapExpression e.1) ∧
      Nonempty (OrdinaryTaylorControl response.family (D.plan Q).working.taylorOrder) ∧
      (∀ i, (response.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (response.family.test i).workingAnchor) ∧
      PlannedCuts (D.plan Q) response ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension Q → ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
        PacketLabelGrowthAt response.family response.evaluation L H (D.uniform_forward_anchors.growthBound L)) ∧
      (∀ L : PacketRequest m n k b, L.labels ⊆ (D.plan Q).working.labels →
        (∀ u ∈ L.domainUses, u ∈ (D.plan Q).working.domainUses) → L.derivatives ⊆ (D.plan Q).working.derivatives →
        (∀ t ∈ L.transitions, t ∈ (D.plan Q).working.transitions) → ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
        PacketLabelGrowthAt response.family response.evaluation L H (D.uniform_forward_anchors.growthBound L)) ∧
      (∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets response far) ∧
      ResponseSourceLosses response

/-- The complex lifts of the data at the marks of the free paths, the later starts of its certified families, when
the two sides of the packet have one zero germ, the inputs of its replies prepared below a ceiling at these lifts, and
the answers of the continuation on forward targets (`ForwardAnswers`).
Source: `03-separation.tex:91–147,1128–1166,1211–1218`;
`04-calculus.tex:34–77,128–134,197–205,223–241,494–615,663–713,751–817`. -/
def ContinuesAtMarks (V : ServedChart C) (data : PacketData C) : Prop :=
  CertifiedFamilyStartRestrictions data.uniform_forward_anchors ∧
    ∃ paths : RoomComplexPathSupply C data, MarkedSamples V.mark paths.rooms paths.evaluations paths.ready ∧
      (ZeroGermsAgree C → PreparedReplyInputsBelow data paths) ∧ ForwardAnswers data paths

/-- Packet data of the frame over its served chart, assembled from the paths of the chart.
Source: `03-separation.tex:78–205,1107–1166,1211–1299,1335–1392`; `04-calculus.tex:34–77,95–158,223–241,663–817`. -/
theorem Histories.frameDatum (H : P.Histories) (regime : PacketRegimeWitness C) (later : H.LaterFamilies)
    (targets : H.TargetFamilies) (probes : H.ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (continues : ContinuesAtMarks V (H.datum regime later targets probes order coherence))
    (carried : H.CarriedTargets)
    (orders : ∀ R : PacketRequest m n k b, ∃ bound : ℕ, ∀ R', R.SameBeforeCeiling R' →
      (P.answers.working (P.first R')).jetOrder ≤ bound ∧ (P.answers.working (P.first R')).taylorOrder ≤ bound)
    (agree : ∀ R : PacketRequest m n k b, ∃ W₀ : PacketRequest m n k b, ∀ R', R.SameBeforeCeiling R' →
      W₀.SameBeforeCeiling (P.answers.working (P.first R'))) :
    FrameDatum V (H.datum regime later targets probes order coherence) := by
  obtain ⟨starts, paths, marked, -⟩ := continues
  refine ⟨rfl, ⟨⟨paths⟩, starts, CertifiedFamilyRebaseDomains.of_rebaseWithRoomInclusions later,
    packetDatumOnCarriedHistories_forward V.carrier regime P.plan (fun R => P.answers.ordinary (P.first R)) order coherence
      H.supply (H.production regime later targets probes) growth rfl P.replies H.labels P.plan_rates⟩,
    ⟨fun _ _ _ rooms => rooms, H.carried, paths, marked⟩, carried, orders, agree⟩

/-- The packet data of the frame hands out, along each certified family and every later request, successors whose rooms
lie inside the rooms of the source at every abscissa: the rebase clause with the room inclusions.
Source: `03-separation.tex:91–112,1211–1287,1335–1392`. -/
theorem Histories.datum_rebaseRooms (H : P.Histories) (regime : PacketRegimeWitness C) (later : H.LaterFamilies)
    (targets : H.TargetFamilies) (probes : H.ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan) :
    RebaseWithRoomInclusions (H.datum regime later targets probes order coherence).availability
      (H.datum regime later targets probes order coherence).uniform_forward_anchors.rateConstant
      (H.datum regime later targets probes order coherence).uniform_forward_anchors.growthBound
      (H.datum regime later targets probes order coherence).uniform_forward_anchors.certified True :=
  later

end OwnAnswers

/-- A request whose ordinary room lies in a given open set about the ordinary point, with Taylor order at least ten and
angles below a given positive ceiling, which a given request pays. -/
theorem exists_paidRequestIn (R : PacketRequest m n k b) {near : Set (ComplexSpace n)} (opened : IsOpen near)
    (contains : complexify b ∈ near) (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j) :
    ∃ R' : PacketRequest m n k b, PaysFiniteRequest R R' ∧ R'.retainedJoins = R.retainedJoins ∧
      R'.ordinary.larger ⊆ near ∧ 10 ≤ R'.taylorOrder ∧ ∀ j, R'.maximumJoinEpsilon j ≤ ceiling j := by
  have germ : complexify b ∈ R.ordinary.smaller ∩ near := ⟨R.ordinary.contains_germ, contains⟩
  obtain ⟨room, -, inside⟩ := exists_outerRoom (K := {complexify b}) isCompact_singleton (convex_singleton _) rfl
    (R.ordinary.smaller_open.inter opened) (singleton_subset_iff.mpr germ)
  have smallerR : R.ordinary.smaller ⊆ R.ordinary.larger :=
    subset_closure.trans R.ordinary.closure_inside
  have smallerRoom : room.smaller ⊆ room.larger := subset_closure.trans room.closure_inside
  let R' : PacketRequest m n k b := { R with
    ordinary := room
    taylorOrder := max R.taylorOrder 10
    maximumJoinEpsilon := fun j => min (R.maximumJoinEpsilon j) (ceiling j)
    maximumJoinEpsilon_positive := fun j => lt_min (R.maximumJoinEpsilon_positive j) (positive j) }
  refine ⟨R', ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => min_le_left _ _, fun _ h => h,
    subset_rfl, le_rfl, le_max_left _ _, le_rfl, (smallerRoom.trans inside).trans inter_subset_left,
    (inside.trans inter_subset_left).trans smallerR, fun _ h => h⟩, fun _ h => h, le_rfl, le_rfl⟩, rfl,
    inside.trans inter_subset_right, le_max_right _ _, fun _ => min_le_right _ _⟩

/-- The answers of a scalar whose angles lie below a ceiling. Later answers have smaller angles, so they stay below it.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,494–537`. -/
def ScalarAnswers.below {chart : FamilyCarrier C} {Out : PacketCore Tag F n b} (P : ScalarAnswers chart Out growth)
    (ceiling : Fin m → ℝ) : ScalarAnswers chart Out growth where
  Answer := {a : P.Answer // ∀ j, (P.working a).maximumJoinEpsilon j ≤ ceiling j}
  working a := P.working a.1
  cuts a := P.cuts a.1
  ordinary a := P.ordinary a.1
  background a := P.background a.1
  later a R extension := by
    obtain ⟨a', paid, later, joins, room⟩ := P.later a.1 R extension
    exact ⟨⟨a', fun j => (later.1.2.2.2.2.2.1 j).trans (a.2 j)⟩, paid, later, joins, room⟩
  reply a := P.reply a.1

/-- The request with the data of a given one before the ceiling, and with angles, side weight and backstep one. Two
requests which agree before the ceiling have the same one. -/
def _root_.Hilbert16.Blueprint.PacketRequest.unitControls (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    minimumSideWeight := 1
    minimumSideWeight_positive := one_pos
    maximumJoinEpsilon := fun _ => 1
    maximumJoinEpsilon_positive := fun _ => one_pos
    backstep := 1
    backstep_positive := one_pos }

theorem _root_.Hilbert16.Blueprint.PacketRequest.SameBeforeCeiling.unitControls_eq {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') : R'.unitControls = R.unitControls := by
  cases R
  cases R'
  cases h
  try dsimp only at *
  subst_vars
  rfl

theorem lowerAngles_sameBeforeCeiling (R : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j) :
    R.SameBeforeCeiling (R.lowerAngles c positive) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pays_lowerAngles (R : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j) :
    PaysFiniteRequest R (R.lowerAngles c positive) :=
  ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => min_le_left _ _, fun _ h => h, subset_rfl,
    le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩, fun _ h => h, le_rfl, le_rfl⟩

/-- A later request of a joinless request stays later with its angles lowered. -/
theorem later_lowerAngles {U R : PacketRequest m n k b} (later : LaterRequestExtension U R)
    (joinless : U.retainedJoins = ∅) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j) :
    LaterRequestExtension U (R.lowerAngles c positive) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, -, rest⟩ := later
  exact ⟨⟨h1, h2, h3, h4, h5, fun j => (min_le_left _ _).trans (h6 j), h7, h8, h9, h10, h11, h12, h13, h14⟩,
    fun j held => by rw [joinless] at held; exact absurd held (Finset.notMem_empty j), rest⟩

/-- Form J of the later requests, named until it is a conjunct of `LaterRequestExtension`: once a join is retained, the
orders do not grow. -/
def OrdersKeptAfterJoin (m k : ℕ) (b : Space n) : Prop :=
  ∀ R R' : PacketRequest m n k b, LaterRequestExtension R R' → R.retainedJoins.Nonempty →
    R'.jetOrder ≤ R.jetOrder ∧ R'.taylorOrder ≤ R.taylorOrder

/-- The order part of the later requests only after a join, named until it is a conjunct of `LaterRequestExtension`:
once a join is retained, the orders of a later request are at most the larger of the old ones and two (the child
requests raise the Taylor order to two). Before the first join the orders are free. -/
def OrdersCappedAfterJoin (m k : ℕ) (b : Space n) : Prop :=
  ∀ R R' : PacketRequest m n k b, LaterRequestExtension R R' → R.retainedJoins.Nonempty →
    R'.jetOrder ≤ max R.jetOrder 2 ∧ R'.taylorOrder ≤ max R.taylorOrder 2

/-- Orders kept after a join are capped after it. -/
theorem OrdersKeptAfterJoin.capped (h : OrdersKeptAfterJoin m k b) : OrdersCappedAfterJoin m k b :=
  fun R R' later joined => ⟨((h R R' later joined).1).trans (le_max_left _ _),
    ((h R R' later joined).2).trans (le_max_left _ _)⟩

/-- The later answers of a joinless answer have their orders bounded before the angles of the later request: one bound
for the later requests which agree before the ceiling. -/
def ScalarAnswers.JoinlessLaterBounded {chart : FamilyCarrier C} {Out : PacketCore Tag F n b}
    (P : ScalarAnswers chart Out growth) : Prop :=
  ∀ a R, (P.working a).retainedJoins = ∅ → LaterRequestExtension (P.working a) R → ∃ bound : ℕ,
    ∀ R', R.SameBeforeCeiling R' → LaterRequestExtension (P.working a) R' →
      ∃ a', PaysFiniteRequest R' (P.working a') ∧ LaterRequestExtension (P.working a) (P.working a') ∧
        (P.working a').retainedJoins = R'.retainedJoins ∧
        (OrdinaryRoomFits Out ((P.working a).withRoom R'.ordinary) R' →
          R'.ordinary.larger ⊆ (P.working a').ordinary.larger ∧
          OrdinaryRoomFits Out ((P.working a).withRoom R'.ordinary) (P.working a')) ∧
        (P.working a').jetOrder ≤ bound ∧ (P.working a').taylorOrder ≤ bound

/-- The member scalars of a list with answered requests have their later answers bounded: a joinless answer bounds the
orders of the answers of the later requests which agree with a given one before the ceiling, by the orders of that one.
Source: `03-separation.tex:91–112,132–147,191–204`; `04-calculus.tex:34–77,494–537`. -/
theorem ListAnswers.scalar_joinlessLaterBounded {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
    (S : ListAnswers V L G) (shapes : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (e : Fin v) :
    (S.scalar (X := V.carrier) shapes rfl e).JoinlessLaterBounded := by
  rintro ⟨⟨a, O⟩, on, small, large⟩ R joinless later
  obtain ⟨bound, serve⟩ := S.later_bounded a {e} ⟨e, rfl⟩ on joinless (ListRequest.common v R)
    (max R.jetOrder R.taylorOrder)
  refine ⟨bound, fun R' same later' => ?_⟩
  have original : LaterRequestExtension ((S.working a).member e) R' := laterRequest_of_smallerRoom small large later'
  -- the later request at the items of the given one
  have self : R'.withItems R = R' :=
    PacketRequest.withItems_eq_self same.labels.symm same.domainUses.symm same.derivatives.symm same.transitions.symm
      same.normalizations.symm same.ordinaryDomainRequirements.symm
  let L' : ListRequest m n k v b := ⟨R', fun _ => R⟩
  have asked (e' : Fin v) (here : e' ∈ ({e} : Set (Fin v))) : L'.member e' = R' ∧ e' = e := ⟨self, here⟩
  obtain ⟨a', on', each, joins, fits, jet, taylor⟩ := serve L' same.retainedJoins (fun _ _ => rfl)
    (same.jetOrder.le.trans (le_max_left _ _)) (same.taylorOrder.le.trans (le_max_right _ _))
    (fun e' here => by obtain ⟨h, rfl⟩ := asked e' here; rw [h]; exact original)
  obtain ⟨paid, extension⟩ := each e rfl
  rw [(asked e rfl).1] at paid
  have before := later'.1
  have after := paid.refines
  refine ⟨⟨⟨a', (S.working a').controls.ordinary⟩, on', Subset.rfl, Subset.rfl⟩, paid,
    laterRequest_to_smallerRoom extension (after.2.2.2.2.2.2.2.2.2.2.2.1.trans before.2.2.2.2.2.2.2.2.2.2.2.1)
      (after.2.2.2.2.2.2.2.2.2.2.2.2.1.trans before.2.2.2.2.2.2.2.2.2.2.2.2.1), joins, fun fit => ?_, jet, taylor⟩
  obtain ⟨room, member⟩ := fits fun e' here => by obtain ⟨h, rfl⟩ := asked e' here; rw [h]; exact fit
  exact ⟨room, member e rfl⟩

/-- The answers of a scalar below ceilings given for each bound of the orders, with Taylor order at least two: orders at
most a bound and angles below its ceiling. A later answer after a retained join keeps the bound, since its orders are at
most the larger of the old ones and two and the bound is at least two; a later answer of a joinless answer takes the
bound of its class before the ceiling, with the angles of the later request lowered to the ceiling of that bound.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:34–77,417–425,494–537`. -/
def ScalarAnswers.belowOrders {chart : FamilyCarrier C} {Out : PacketCore Tag F n b}
    (P : ScalarAnswers chart Out growth) (ceiling : ℕ → Fin m → ℝ) (positive : ∀ T j, 0 < ceiling T j)
    (kept : OrdersCappedAfterJoin m k b) (bounded : P.JoinlessLaterBounded) : ScalarAnswers chart Out growth where
  Answer := {a : P.Answer // BelowCeilings ceiling (P.working a) ∧ 2 ≤ (P.working a).taylorOrder}
  working a := P.working a.1
  cuts a := P.cuts a.1
  ordinary a := P.ordinary a.1
  background a := P.background a.1
  later a R extension := by
    by_cases joinless : (P.working a.1).retainedJoins = ∅
    · obtain ⟨bound, answer⟩ := bounded a.1 R joinless extension
      obtain ⟨a', paid, later, joins, room, jet, taylor⟩ := answer (R.lowerAngles (ceiling bound) (positive bound))
        (lowerAngles_sameBeforeCeiling R _ _) (later_lowerAngles extension joinless _ _)
      exact ⟨⟨a', ⟨bound, jet, taylor, fun j => (paid.refines.2.2.2.2.2.1 j).trans (min_le_right _ _)⟩,
        a.2.2.trans later.1.2.2.2.2.2.2.2.2.2.1⟩, (pays_lowerAngles R _ _).trans paid, later, joins, fun fits => room fits⟩
    · obtain ⟨a', paid, later, joins, room⟩ := P.later a.1 R extension
      obtain ⟨⟨T, jet, taylor, under⟩, two⟩ := a.2
      obtain ⟨jet', taylor'⟩ := kept _ _ later (Finset.nonempty_iff_ne_empty.mpr joinless)
      have high : 2 ≤ T := two.trans taylor
      exact ⟨⟨a', ⟨T, jet'.trans (max_le jet high), taylor'.trans (max_le taylor high),
        fun j => (later.1.2.2.2.2.2.1 j).trans (under j)⟩, two.trans later.1.2.2.2.2.2.2.2.2.2.1⟩, paid, later, joins,
        room⟩
  reply a := P.reply a.1

/-- The answers of a member with the core of the frame, at requests whose ordinary rooms lie in a given open set about the
ordinary point, with Taylor orders at least ten, and with all angles below a given positive ceiling. The orders of the
answers are bounded on the requests which agree with a given one before the ceiling of its angles.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,494–537`. -/
theorem ListAnswers.ownAnswers_exist {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
    (S : ListAnswers V L G) (shapes : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (c₀ : Fin v)
    (core : (L c₀).core = C) {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : complexify b ∈ near)
    (ceiling : ℕ → Fin m → ℝ) (positive : ∀ T j, 0 < ceiling T j) (kept : OrdersCappedAfterJoin m k b)
    (bounded : (S.scalar (X := V.carrier) shapes rfl c₀).JoinlessLaterBounded) :
    ∃ P : OwnAnswers V (G c₀), (∀ R, (P.answers.working (P.first R)).ordinary.larger ⊆ near) ∧
      (∀ a, BelowCeilings ceiling (P.answers.working a)) ∧
      (∀ R, 10 ≤ (P.answers.working (P.first R)).taylorOrder) ∧
      (∀ R : PacketRequest m n k b, ∃ bound : ℕ, ∀ R', R.SameBeforeCeiling R' →
        (P.answers.working (P.first R')).jetOrder ≤ bound ∧ (P.answers.working (P.first R')).taylorOrder ≤ bound) ∧
      (∀ R : PacketRequest m n k b, ∃ W₀ : PacketRequest m n k b, ∀ R', R.SameBeforeCeiling R' →
        W₀.SameBeforeCeiling (P.answers.working (P.first R'))) ∧ P.ClassOrders ceiling := by
  choose X paidX joinsX insideX ordersX _lowX using fun R => exists_paidRequestIn R opened contains (fun _ => 1)
    (fun _ => one_pos)
  choose top topPositive serveAll using fun Rw : PacketRequest m n k b => S.initial Rw
  choose room roomOpen roomContains bound W₀ serve using
    fun Rw : PacketRequest m n k b => serveAll Rw Rw (PacketRequest.SameItems.refl Rw)
  let Y (R : PacketRequest m n k b) : PacketRequest m n k b := { X R.unitControls with
    minimumSideWeight := max R.minimumSideWeight (X R.unitControls).minimumSideWeight
    minimumSideWeight_positive := lt_max_of_lt_left R.minimumSideWeight_positive
    maximumJoinEpsilon := fun j =>
      min (R.maximumJoinEpsilon j) (min ((X R.unitControls).maximumJoinEpsilon j)
        (min (top (X R.unitControls) j) (ceiling (bound (X R.unitControls)) j)))
    maximumJoinEpsilon_positive := fun j => lt_min (R.maximumJoinEpsilon_positive j)
      (lt_min ((X R.unitControls).maximumJoinEpsilon_positive j)
        (lt_min (topPositive (X R.unitControls) j) (positive _ j)))
    backstep := max R.backstep (X R.unitControls).backstep
    backstep_positive := lt_max_of_lt_left R.backstep_positive }
  have sameY (R : PacketRequest m n k b) : (X R.unitControls).SameBeforeCeiling (Y R) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have paysY (R : PacketRequest m n k b) : PaysFiniteRequest R (Y R) := by
    obtain ⟨⟨labels, joins, derivatives, uses, -, -, transitions, normalizations, jet, taylor, -, smaller, larger,
      requirements⟩, buffers, safe, collar⟩ := paidX R.unitControls
    exact ⟨⟨labels, joins, derivatives, uses, le_max_left _ _, fun _ => min_le_left _ _, transitions, normalizations,
      jet, taylor, le_max_left _ _, smaller, larger, requirements⟩, buffers, safe, collar⟩
  choose a W on same later joins _ jet taylor agree using fun R => serve (X R.unitControls) (Y R) (sameY R)
    fun j _ => (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have paid (R : PacketRequest m n k b) : PaysFiniteRequest R (W R) := (paysY R).trans (pays_of_later (later R))
  let R₀ := S.scalar (X := V.carrier) shapes rfl c₀
  let first (R : PacketRequest m n k b) : R₀.Answer :=
    ⟨(a R, (S.working (a R)).controls.ordinary), S.on_subset _ _ _ (subset_univ _) (on R), Subset.rfl, Subset.rfl⟩
  have working (R : PacketRequest m n k b) : R₀.working (first R) = W R := same R c₀
  have moved : ∀ (Out : PacketCore Tag F n b) (_ : (L c₀).core = Out),
      ∃ P : ScalarAnswers V.carrier Out (G c₀), (∃ f : PacketRequest m n k b → P.Answer, ∀ R, P.working (f R) = W R) ∧
        P.JoinlessLaterBounded := by
    rintro _ rfl
    exact ⟨R₀, ⟨first, working⟩, bounded⟩
  obtain ⟨P, ⟨f, read⟩, boundedP⟩ := moved C core
  have low (R : PacketRequest m n k b) : BelowCeilings ceiling (P.working (f R)) := by
    rw [read R]
    exact ⟨bound (X R.unitControls), jet R, taylor R, fun j => ((later R).1.2.2.2.2.2.1 j).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have two (R : PacketRequest m n k b) : 2 ≤ (P.working (f R)).taylorOrder := by
    rw [read R]
    exact le_trans (by norm_num) ((ordersX R.unitControls).trans (later R).1.2.2.2.2.2.2.2.2.2.1)
  have keepsW (R : PacketRequest m n k b) (j : Fin m) (hj : j ∈ R.retainedJoins)
      (hle : R.maximumJoinEpsilon j ≤ min ((X R.unitControls).maximumJoinEpsilon j)
        (min (top (X R.unitControls) j) (ceiling (bound (X R.unitControls)) j))) :
      R.maximumJoinEpsilon j ≤ (P.working (f R)).maximumJoinEpsilon j := by
    rw [read R]
    have hY : j ∈ (Y R).retainedJoins := by
      change j ∈ (X R.unitControls).retainedJoins
      rw [joinsX R.unitControls]
      exact hj
    exact (le_min le_rfl hle).trans ((later R).2.1 j hY)
  let f' (R : PacketRequest m n k b) : (P.belowOrders ceiling positive kept boundedP).Answer := ⟨f R, low R, two R⟩
  refine ⟨⟨P.belowOrders ceiling positive kept boundedP, shapes c₀, f', fun R => read R ▸ paid R,
    fun R => ((congrArg PacketRequest.retainedJoins (read R)).trans (joins R)).trans (joinsX R.unitControls),
    fun R j => min ((X R.unitControls).maximumJoinEpsilon j)
      (min (top (X R.unitControls) j) (ceiling (bound (X R.unitControls)) j)),
    fun R j => lt_min ((X R.unitControls).maximumJoinEpsilon_positive j)
      (lt_min (topPositive (X R.unitControls) j) (positive _ j)),
    fun R R' h => by simp only [h.unitControls_eq], fun R j hj hle => keepsW R j hj hle⟩,
    fun R => ?_, fun a => a.2.1, fun R => ?_, fun R => ⟨bound (X R.unitControls), fun R' h => ?_⟩,
    fun R => ⟨W₀ (X R.unitControls), fun R' h => ?_⟩,
    ⟨fun R => bound (X R.unitControls), fun R R' h => by dsimp only; rw [h.unitControls_eq], fun R => ?_, fun R R' h => ?_⟩⟩
  · change (P.working (f R)).ordinary.larger ⊆ near
    rw [read R]
    exact (later R).1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (insideX R.unitControls)
  · change 10 ≤ (P.working (f R)).taylorOrder
    rw [read R]
    exact (ordersX R.unitControls).trans (later R).1.2.2.2.2.2.2.2.2.2.1
  · change (P.working (f R')).jetOrder ≤ _ ∧ (P.working (f R')).taylorOrder ≤ _
    rw [read R']
    have fixed : bound (X R'.unitControls) = bound (X R.unitControls) := by rw [h.unitControls_eq]
    exact ⟨(jet R').trans_eq fixed, (taylor R').trans_eq fixed⟩
  · change (W₀ (X R.unitControls)).SameBeforeCeiling (P.working (f R'))
    rw [read R', ← h.unitControls_eq]
    exact agree R'
  · change (P.working (f R)).jetOrder ≤ _ ∧ (P.working (f R)).taylorOrder ≤ _ ∧
      ∀ j, (P.working (f R)).maximumJoinEpsilon j ≤ _
    rw [read R]
    exact ⟨jet R, taylor R, fun j => ((later R).1.2.2.2.2.2.1 j).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  · change (P.working (f R)).SameBeforeCeiling (P.working (f R'))
    rw [read R, read R']
    have fixed : W₀ (X R'.unitControls) = W₀ (X R.unitControls) := by rw [h.unitControls_eq]
    exact (agree R).symm.trans (fixed ▸ agree R')

/-- The paths which a service with one neighbourhood has to supply at the answers of the scalar of the frame whose
ordinary rooms lie in the neighbourhood, with Taylor orders at least ten, whose first answers lie below the ceiling of one
bound of their orders for all requests which agree before the ceiling.
Source: `02-flags.tex:288–407,429–487,659–697`; `03-separation.tex:91–112,1107–1166,1211–1299,1335–1392`;
`04-calculus.tex:34–77,223–241,663–817`. -/
def RoomServicePaths (V : ServedChart C) : Prop :=
  ∀ near (S : RoomService V near) (growth : PacketRequest m n k b → ℝ) (P : OwnAnswers V growth),
    (∀ R, (P.answers.working (P.first R)).ordinary.larger ⊆ near) →
    (∀ a, S.Below (P.answers.working a)) →
    (∀ R, 10 ≤ (P.answers.working (P.first R)).taylorOrder) → P.ClassOrders S.ceiling →
    ∀ (regime : PacketRegimeWitness C)
    (order : ℕ) (coherence : PacketCoherence C order P.plan),
    ∃ (H : P.Histories) (later : H.LaterFamilies) (targets : H.TargetFamilies) (probes : H.ProbesAndAims),
      OwnAnswers.ContinuesAtMarks V (H.datum regime later targets probes order coherence) ∧ H.CarriedTargets

/-- Packet data of a frame whose core is a member of a list with answered requests, with its complex continuation at the
marks of the free paths, the later starts of its certified families and, when the two sides have one zero germ, the
inputs of its replies prepared below a ceiling (`OwnAnswers.ContinuesAtMarks`).
Source: `03-separation.tex:78–205,1107–1166,1211–1299`; `04-calculus.tex:34–77,90–158,223–241,663–817`. -/
theorem ListAnswers.frameDatum_exists {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
    (S : ListAnswers V L G) (shapes : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (c₀ : Fin v)
    (core : (L c₀).core = C) (regime : PacketRegimeWitness C) (order : ℕ)
    (coherence : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R, PacketCoherence C order plan)
    {near : Set (ComplexSpace n)} (service : RoomService V near) (paths : RoomServicePaths V)
    (kept : OrdersCappedAfterJoin m k b) (joinless : (S.scalar (X := V.carrier) shapes rfl c₀).JoinlessLaterBounded) :
    ∃ context : PacketData C, FrameDatum V context ∧ context.coherenceOrder = order ∧
      OwnAnswers.ContinuesAtMarks V context := by
  obtain ⟨P, inside, below, orders, bounded, agree, classes⟩ := S.ownAnswers_exist shapes c₀ core
    service.neighbourhood.opened service.neighbourhood.contains service.ceiling service.ceiling_positive kept joinless
  obtain ⟨H, later, targets, probes, continues, carried⟩ :=
    paths near service _ P inside below orders classes regime order (coherence P.plan)
  exact ⟨_, H.frameDatum regime later targets probes order (coherence P.plan) continues carried bounded agree, rfl,
    continues⟩

namespace ReserveDraft

/-- Retain the answer and its reserve below a fixed angle ceiling. -/
def PreparedScalarAnswers.below {chart : FamilyCarrier C} {Out : PacketCore Tag F n b} (P : PreparedScalarAnswers chart Out growth)
    (ceiling : Fin m → ℝ) : PreparedScalarAnswers chart Out growth where
  Answer := {a : P.Answer // ∀ j, (P.working a).maximumJoinEpsilon j ≤ ceiling j}
  working a := P.working a.1
  cuts a := P.cuts a.1
  ordinary a := P.ordinary a.1
  background a := P.background a.1
  later a R extension := by
    obtain ⟨a', paid, later, joins, room⟩ := P.later a.1 R extension
    exact ⟨⟨a', fun j => (later.1.2.2.2.2.2.1 j).trans (a.2 j)⟩, paid, later, joins, room⟩
  reserve a := P.reserve a.1
  reserve_nonnegative a := P.reserve_nonnegative a.1
  reply a := P.reply a.1

def PreparedScalarAnswers.JoinlessLaterBounded {chart : FamilyCarrier C} {Out : PacketCore Tag F n b}
    (P : PreparedScalarAnswers chart Out growth) : Prop :=
  ∀ a R, (P.working a).retainedJoins = ∅ → LaterRequestExtension (P.working a) R → ∃ bound : ℕ,
    ∀ R', R.SameBeforeCeiling R' → LaterRequestExtension (P.working a) R' →
      ∃ a', PaysFiniteRequest R' (P.working a') ∧ LaterRequestExtension (P.working a) (P.working a') ∧
        (P.working a').retainedJoins = R'.retainedJoins ∧
        (OrdinaryRoomFits Out ((P.working a).withRoom R'.ordinary) R' →
          R'.ordinary.larger ⊆ (P.working a').ordinary.larger ∧
          OrdinaryRoomFits Out ((P.working a).withRoom R'.ordinary) (P.working a')) ∧
        (P.working a').jetOrder ≤ bound ∧ (P.working a').taylorOrder ≤ bound

/-- Forward the selected reserve at each order-indexed angle ceiling. -/
def PreparedScalarAnswers.belowOrders {chart : FamilyCarrier C} {Out : PacketCore Tag F n b}
    (P : PreparedScalarAnswers chart Out growth) (ceiling : ℕ → Fin m → ℝ) (positive : ∀ T j, 0 < ceiling T j)
    (kept : OrdersCappedAfterJoin m k b) (bounded : P.JoinlessLaterBounded) : PreparedScalarAnswers chart Out growth where
  Answer := {a : P.Answer // BelowCeilings ceiling (P.working a) ∧ 2 ≤ (P.working a).taylorOrder}
  working a := P.working a.1
  cuts a := P.cuts a.1
  ordinary a := P.ordinary a.1
  background a := P.background a.1
  later a R extension := by
    by_cases joinless : (P.working a.1).retainedJoins = ∅
    · obtain ⟨bound, answer⟩ := bounded a.1 R joinless extension
      obtain ⟨a', paid, later, joins, room, jet, taylor⟩ := answer (R.lowerAngles (ceiling bound) (positive bound))
        (lowerAngles_sameBeforeCeiling R _ _) (later_lowerAngles extension joinless _ _)
      exact ⟨⟨a', ⟨bound, jet, taylor, fun j => (paid.refines.2.2.2.2.2.1 j).trans (min_le_right _ _)⟩,
        a.2.2.trans later.1.2.2.2.2.2.2.2.2.2.1⟩, (pays_lowerAngles R _ _).trans paid, later, joins, fun fits => room fits⟩
    · obtain ⟨a', paid, later, joins, room⟩ := P.later a.1 R extension
      obtain ⟨⟨T, jet, taylor, under⟩, two⟩ := a.2
      obtain ⟨jet', taylor'⟩ := kept _ _ later (Finset.nonempty_iff_ne_empty.mpr joinless)
      have high : 2 ≤ T := two.trans taylor
      exact ⟨⟨a', ⟨T, jet'.trans (max_le jet high), taylor'.trans (max_le taylor high),
        fun j => (later.1.2.2.2.2.2.1 j).trans (under j)⟩, two.trans later.1.2.2.2.2.2.2.2.2.2.1⟩, paid, later, joins,
        room⟩
  reserve a := P.reserve a.1
  reserve_nonnegative a := P.reserve_nonnegative a.1
  reply a := P.reply a.1

#print axioms PreparedScalarAnswers.below
#print axioms PreparedScalarAnswers.belowOrders

end ReserveDraft

#print axioms OwnAnswers.forwardReplies
#print axioms OwnAnswers.Histories.frameDatum
#print axioms ListAnswers.scalar_joinlessLaterBounded
#print axioms ScalarAnswers.below
#print axioms ScalarAnswers.belowOrders
#print axioms OrdersKeptAfterJoin.capped
#print axioms ListAnswers.ownAnswers_exist
#print axioms ListAnswers.frameDatum_exists

#print axioms OwnAnswers.Histories.datum_rebaseRooms
end Hilbert16.CleanRoom.JointGrowth
