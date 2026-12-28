import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarPaths
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.OriginalSelectedCertificate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.EvaluationRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.InterpolationReady
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.Histories
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.LiftAssembly
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedAtoms
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedEvaluation
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.Pending.StartRestrictedFamilyControls
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.Restriction
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.ChartRooms
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.InitialChartDataOf
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanContinuation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanFits
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlannedResponse
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SelectedFamilyFacts
import Hilbert16.TerminalAtlas.Pending.InitialChartData.UniformContinuation
/-!
# The depth-zero laws of the constant field on a whole refined chart

The old primitives are retested on the refined chart before any new ordinary substitution, with
the laws of their primitive assumption (`04-calculus.tex:1107–1124`, "Suppose the primitive data
can be retested on this flag with Assumption ass:calculus-primitive"). On the whole refined chart
the free domain is the positive orthant: every free input of a test is the real exponential of a
real free logarithm, so the forward free room holds outright (`forwardFreeRoom_of_positive`).
The fitted datum also supplies start restrictions and rebases of certified families.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Filter Hilbert16.TerminalAtlas Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

/-- A core whose free domain is the positive orthant has the forward free room: past the
prescribed backstep the free inputs of every member of a controlled family are positive.
Source: `02-flags.tex:288–336`; `03-separation.tex:78–112`. -/
theorem forwardFreeRoom_of_positive {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (h : C.freeDomain = {v | ∀ j, 0 < v j}) :
    RootForwardFreeRoom C := by
  change Hilbert16.CleanRoom.FarPathFree F b C.freeDomain
  rw [h]
  exact Hilbert16.CleanRoom.farPathFree_positive F b

/-- A test in the angular rooms of its request, evaluated on the constant core of a whole chart,
is in the chart rooms: the core's backgrounds are the chart backgrounds, so the evaluation reads the
chart backgrounds at the test's ordinary values.
Source: `04-calculus.tex:46–52,93–99,128–133`; `03-separation.tex:78–86`. -/
theorem initialChart_chartTestRooms_of_evaluation {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : AngularParameters m}
    (hT : T.InAngularRoomsAt p)
    (Ev : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T) : ChartTestRooms E T := by
  refine ⟨fun sign j z hz l => ?_, hT.2.2⟩
  rw [← Ev.background_identity sign j l z hz]
  obtain ⟨W, r, -, hzW, -, hrep⟩ := (Ev.background sign j l).locally_represented z hz
  obtain ⟨-, hjet⟩ := hrep z ⟨hzW, hz⟩
  rw [hjet []]
  dsimp only [complexIndependentJet]
  refine (FlagRawJet.flagBackgroundRaw_zero (E := E) l j.castSucc r (T.input z)).trans ?_
  exact congrArg (fun w => E.background w l) (funext fun i =>
    Fin.append_left (T.ordinary.value z) (fun j => Complex.exp (T.path.freeLog z j)) i)

/-- Use the fitted constant datum with the chart's own angular rooms for
its planned families. Its evaluations and history remain those of the
original fitted datum.
See `04-calculus.tex:46–77,108–133,663–694`. -/
def initialChartRoomData {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C) :
    PacketData (initialChartCore C hm E C.freeDomain C.free_open subset_rfl) :=
  let D := initialChartDataOf C hm E C.free_open subset_rfl (Eventually.of_forall C.reference_free)
  { D with
    familyRooms := fun _ _ A => ∀ i, ChartTestRooms E (A.test i)
    planned_response := fun R ι A h _ seed => D.planned_response R ι A h trivial seed
    planned_transition := fun R ι A h _ seed t ht =>
      D.planned_transition R ι A h trivial seed t ht
    planned_background := fun R ι A h _ seed l sign j t ht =>
      D.planned_background R ι A h trivial seed l sign j t ht
    planned_growth := fun R ι A h _ seed L hL => D.planned_growth R ι A h trivial seed L hL
    familyRooms_angular := fun _ _ _ admission Ev i => admission.1.elim fun _ h =>
      initialChart_chartTestRooms_of_evaluation C hm E (h.2 i) (Ev i) }

open InitialChartData in
/-- Restrict the existing certified family to the prescribed starts. The
restricted flag evaluations and the fitted response register actual histories
in the same availability.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77`. -/
theorem initialChartRoomData_startRestrictions {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C) :
    CertifiedFamilyStartRestrictions (initialChartRoomData C hm E).uniform_forward_anchors := by
  intro R S s anchor hS hs ha hback
  obtain ⟨R₀, hR₀⟩ :=
    (fittedAvailability_selected C hm E C.free_open subset_rfl (S.history 0)).2.2
  have hR : R = (initialChartFittedPlan C E hm C.free_open subset_rfl R₀).working :=
    (S.request 0).symm.trans hR₀
  subst R
  obtain ⟨cut⟩ := controlledPacket_startRestriction_exists S.family s anchor hs ha
    (fun i => by linarith [hback i])
  let seed := fun i => PlannedFrom.restrictFlag (cut.tests i) (S.evaluation i).flag
  let response := fittedResponse C hm E C.free_open subset_rfl R₀ cut.family seed
  have lift_eq (i : ℕ) : (response.evaluation i).lift = (S.evaluation i).lift := rfl
  have member (i : ℕ) :
      FittedSelectedState C hm E C.free_open subset_rfl
        (chartMemberState cut.family response.evaluation response.bounds i) := by
    obtain ⟨supplied, rooms⟩ := fittedFamily_members C hm E C.free_open subset_rfl S i
    refine ⟨?_, PlannedFrom.restriction_chartRooms (cut.tests i) (hs i) rooms, R₀, rfl⟩
    change SuppliedTest E (cut.family.test i) (response.evaluation i).lift
    rw [lift_eq]
    exact SuppliedTest.of_startRestriction (cut.tests i) supplied
  obtain ⟨controls⟩ := uniformFamilyControls_startRestriction S.family S.controls cut ha
    (fun i => by linarith [hback i])
  let restricted : SelectedHistoryFamily (fittedAvailability C hm E C.free_open subset_rfl) 2
      (initialChartFittedPlan C E hm C.free_open subset_rfl R₀).working :=
    { family := cut.family
      evaluation := response.evaluation
      bounds := response.bounds
      history := fun i => ⟨chartMemberState cut.family response.evaluation response.bounds i, member i⟩
      request := fun _ => rfl
      tests := fun _ => HEq.rfl
      lifts := fun _ => rfl
      forward := by
        intro H hH hcmp backstep hb
        rw [cut.threshold] at hcmp
        obtain ⟨N, hN⟩ := S.forward H hH hcmp backstep hb
        refine ⟨N, fun i hi u hu => ?_⟩
        rw [(cut.tests i).path]
        apply hN i hi u
        rw [(cut.tests i).anchor] at hu
        exact (sub_le_sub_right (ha i) backstep).trans hu
      clock_split := by
        intro e he
        rw [cut.threshold] at he
        exact S.clock_split e he
      controls := controls
      anchors_far := tendsto_atTop_mono
        (fun i => by rw [(cut.tests i).anchor]; exact ha i) S.anchors_far
      rate := by
        intro i j u hu
        rw [(cut.tests i).path]
        rw [(cut.tests i).start] at hu
        exact S.rate i j u (lt_of_le_of_lt (hs i) hu) }
  exact ⟨restricted, fittedFamily_certified C hm E C.free_open subset_rfl restricted
    (chartFamilyStarts_startRestriction cut.tests ha hS.2), cut.tests, lift_eq, cut.threshold⟩

open InitialChartData in
/-- The certified rebase on the initial room datum retains the angular
domains of the original family.
Source: `03-separation.tex:91–112,413–433`; `04-calculus.tex:46–77`. -/
theorem initialChartRoomData_rebaseDomains {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C) :
    CertifiedFamilyRebaseDomains (initialChartRoomData C hm E).uniform_forward_anchors := by
  intro R S hS R' hext _ hval hfit _
  obtain ⟨R₀, hR₀⟩ :=
    (fittedAvailability_selected C hm E C.free_open subset_rfl (S.history 0)).2.2
  have hR : R = (initialChartFittedPlan C E hm C.free_open subset_rfl R₀).working :=
    (S.request 0).symm.trans hR₀
  have hsub : R'.ordinary.larger ⊆ R.ordinary.larger := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsub, -⟩ := hext.1
    exact hsub
  have hkeep := initialChartFittedPlan_keeps C E hm C.free_open subset_rfl R₀ R'
    (by rw [← hR]; exact hsub)
  obtain ⟨ms, hms0, hmsb, hfam⟩ := fittedFamily_continueWithDomains C hm E C.free_open subset_rfl
    S R' hext hval hkeep hS.2
  refine ⟨(initialChartFittedPlan C E hm C.free_open subset_rfl R').working,
    (initialChartFittedPlan C E hm C.free_open subset_rfl R').refines,
    fittedPlan_later C hm E C.free_open subset_rfl hext,
    fittedPlan_fits C hm E C.free_open subset_rfl (R.withRoom R'.ordinary) R' hfit,
    fittedPlan_joins C hm E C.free_open subset_rfl R',
    (initialChartFittedPlan C E hm C.free_open subset_rfl R').collar_window,
    ms, hms0, hmsb, fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts, hdomains⟩ := hfam shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase,
    fittedFamily_certified C hm E C.free_open subset_rfl S' hstarts,
    fittedFamily_growthAt C hm E C.free_open subset_rfl S' R'
      (initialChartFittedPlan C E hm C.free_open subset_rfl R').refines, hdomains⟩

/-- The initial chart prepares the numerical output controls and asks for
small join margins before the input family is chosen.
Source: 02-flags.tex:581–591; 03-separation.tex:91–112; 04-calculus.tex:223–231. -/
abbrev initialChartInterpolationReady {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {Core : PacketCore Tag F n b}
    (D : PacketData Core) (R Q : PacketRequest m n k b) : Prop :=
  plannedComplexInterpolationReady D R Q ∧ ∀ j, Q.maximumJoinEpsilon j ≤ 1 / 2

/-- A prepared input for any finite request can ask for join margins at
most one half.
Source: 02-flags.tex:581–591; 03-separation.tex:91–112. -/
theorem initialChartInterpolationReady_exists {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {Core : PacketCore Tag F n b}
    (D : PacketData Core) (R : PacketRequest m n k b) :
    ∃ Q, initialChartInterpolationReady D R Q := by
  obtain ⟨Q, hQ, _⟩ := plannedComplexInterpolationReady_exists D R 0
  let capped : PacketRequest m n k b := { Q with
    maximumJoinEpsilon := fun j => min (Q.maximumJoinEpsilon j) (1 / 2)
    maximumJoinEpsilon_positive := fun j =>
      lt_min (Q.maximumJoinEpsilon_positive j) (by norm_num) }
  have refines : Q.Refines capped :=
    ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl,
      fun _ => min_le_left _ _, fun _ h => h, subset_rfl, le_rfl, le_rfl,
      le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩
  exact ⟨capped,
    plannedComplexInterpolationReady_enlarge D R Q capped hQ refines rfl
      (fun _ h => h) le_rfl le_rfl, fun _ => min_le_right _ _⟩

/-- Further input preparation preserves the smaller join ceilings.
Source: 03-separation.tex:91–112; 04-calculus.tex:223–231. -/
theorem initialChartInterpolationReady_enlarge {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {Core : PacketCore Tag F n b}
    (D : PacketData Core) (R Q Q' : PacketRequest m n k b)
    (hQ : initialChartInterpolationReady D R Q) (refines : Q.Refines Q')
    (joins : Q'.retainedJoins = Q.retainedJoins)
    (buffers : ∀ p ∈ Q.angularBufferPowers, p ∈ Q'.angularBufferPowers)
    (safe : Q'.safeIntervalLength ≤ Q.safeIntervalLength)
    (collar : Q.collarWindowConstant ≤ Q'.collarWindowConstant) :
    initialChartInterpolationReady D R Q' :=
  ⟨plannedComplexInterpolationReady_enlarge D R Q Q' hQ.1 refines joins buffers safe collar,
    fun j => (refines.2.2.2.2.2.1 j).trans (hQ.2 j)⟩

/-- The interpolation property that retains the requested atom samples and
tags on the selected angular rooms and their later histories. Every
sample stays in its incident bands. The selected states are installed
in a common supply with the growth bounds for each finite request.
Source: 03-separation.tex:91–112,413–433,1211–1218 and
04-calculus.tex:46–77,108–133,288–310,663–817. -/
def initialChartSelectedAngularFamily {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C) : Prop :=
    let Core := initialChartCore C hm E C.freeDomain C.free_open Set.Subset.rfl
    let D := initialChartRoomData C hm E
    ∀ (R Q : PacketRequest m n k b) (hQ : initialChartInterpolationReady D R Q)
      (ι : Type) (A : ControlledPacketTests F b (D.plan Q).working ι)
      (old : ∀ i, PacketEvaluation Core (A.test i)),
      A.Covers (D.plan Q).comparisons → (∀ i, ChartTestRooms E (A.test i)) →
      ∀ (taylor : OrdinaryTaylorControl A (D.plan Q).working.taylorOrder)
        (atoms : List (PacketAtom Core)),
        let I := sourceTrialRequest taylor (D.plan R).working.ordinary D.coherenceOrder
          (complexInterpolationReady_taylor D R Q hQ.1.1) (D.plan R).working.jetOrder 1 zero_lt_one
        ∀ μ : VanishingModulus, ∃ K : ComplexPathLiftControl, ∃ H : RateThreshold m,
          (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
          ∃ S : OrdinaryInterpolationScheme I, ∀ points : ι → ℂ,
            (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
            (∀ i j a, 0 < a → a ≤ (D.plan Q).working.taylorOrder →
              ‖realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ))
                (points i).re‖ ≤ μ.value (points i).re) →
            (∀ i, H.Ready (A.test i).path (points i).re) →
            (∀ i, points i ∈ (A.test i).ordinary.domain ∧ points i ∈ (A.test i).path.domain) →
            (∀ i a, a ∈ atoms → points i ∈ a.domain (old i)) →
            (∀ i, (points i).im ≠ 0) →
            (∀ i, ∃ sign j, points i ∈ ((A.test i).geometry.room sign j).domain) →
            (∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈
              (D.plan R).working.ordinary.smaller) →
            ∃ (data : OrdinaryInterpolationFamilyInput S ι) (U : ControlledOrdinaryInterpolants data)
              (family : ControlledPacketTests F b (D.plan R).working ι)
              (tags : ι → Bool → Fin m → FlagLift F)
              (rooms : ∀ i, ChartTestRooms E (family.test i))
              (rootTags : ∀ i, tags i true ⟨0, hm⟩ = tags i false ⟨0, hm⟩)
              (validTags : ∀ i sign j, InitialChartBandTagValid (family.test i) sign j (tags i sign j)),
              OriginalSelectedCertificate S (fun i => (A.test i).ordinary) data U points ∧
              family.Covers (D.plan R).comparisons ∧
              (∀ i, (family.test i).path.freeLog = (A.test i).path.freeLog) ∧
              (∀ i, (family.test i).ordinary.value =
                (U.completeTest i (D.plan R).working.jetOrder).value) ∧
              (∀ i, (family.test i).ordinary.real_reference = (U.family.test i).real_reference) ∧
              (∀ i a, a ∈ atoms → ∀ sign j, initialChartAtomUsesBand a sign j →
                tags i sign j = (old i).lift sign j) ∧
              (∀ i, points i ∈ (family.test i).ordinary.domain ∧
                (family.test i).ordinary.value (points i) ∈ E.domain) ∧
              (∀ i sign j l, PacketAtom.background sign j l ∈ atoms ∨
                PacketAtom.logarithm sign j l ∈ atoms →
                points i ∈ ((family.test i).geometry.room sign j).domain) ∧
              (∀ i, (family.test i).workingAnchor ≤ (points i).re) ∧
              (∀ i, family.threshold.Ready (family.test i).path (points i).re) ∧
              family.commonBound ≤ K.constant ∧
              (∀ L u, (family.smallJets L).value u ≤ (K.smallJets L).value u) ∧
              (∀ u, family.geometry_error.value u ≤ K.geometryError.value u) ∧
              (∀ i, (family.test i).geometry.polylogPower ≤ K.polylogPower) ∧
              (∀ i, (family.test i).geometry.bufferPower ≤ K.bufferPower) ∧
              (∀ i sign j, points i ∈ ((A.test i).geometry.room sign j).domain →
                points i ∈ ((family.test i).geometry.room sign j).domain) ∧
              ∃ (supply : PacketPathSupply Core D) (history : ι → supply.History),
                AvailabilityLabelGrowth supply D.uniform_forward_anchors.growthBound ∧
                ∀ i, supply.state (history i) =
                  initialChart_memberStateAtTags C hm E R family tags rooms rootTags validTags i

open InitialChartData in
/-- Assemble the constant chart's selected lifts and its fitted responses at
each finite prepared request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,108–122,663–794. -/
private def initialChartRoomPathSupply {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    (angularFamily : initialChartSelectedAngularFamily C hm E) :
    RoomComplexPathSupply _ (initialChartRoomData C hm E) := by
  let D := initialChartRoomData C hm E
  refine {
    rooms := TestwiseRooms.toSupplyRooms (D := D)
      { room := fun _ t => ChartTestRooms E t, family_iff := fun _ _ _ => Iff.rfl }
    evaluations := DatumEvaluationRooms.unrestricted _ D
    ready := initialChartInterpolationReady D
    ready_exists := initialChartInterpolationReady_exists D
    ready_enlarge := initialChartInterpolationReady_enlarge D
    refines := fun R Q h => (complexSupplyReady_spec D R Q h.1.1.1).1
    retained_joins := fun R Q h => (complexSupplyReady_spec D R Q h.1.1.1).2.1
    buffer_requests := fun R Q h => (complexSupplyReady_spec D R Q h.1.1.1).2.2.1
    safe_interval := fun R Q h => (complexSupplyReady_spec D R Q h.1.1.1).2.2.2.1
    collar_window := fun R Q h => (complexSupplyReady_spec D R Q h.1.1.1).2.2.2.2.1
    order := fun R Q h => (complexSupplyReady_spec D R Q h.1.1.1).2.2.2.2.2
    planned := fun _ _ h => h.1.2
    controlled_response := fun _ Q _ _ A seed _ rooms taylor =>
      ⟨fittedResponse C hm E C.free_open Set.Subset.rfl Q A seed,
        trivial, rooms, ⟨taylor⟩, fun _ => rfl, fun _ => le_rfl,
        ⟨fun t ht => InitialChartData.fittedResponse_transition C hm E C.free_open Set.Subset.rfl Q A seed t ht,
          fun l sign j t ht => InitialChartData.fittedResponse_background C hm E C.free_open Set.Subset.rfl Q A seed l sign j t ht⟩,
        fun L hL => InitialChartData.fittedResponse_growth C hm E C.free_open Set.Subset.rfl Q A seed L hL,
        (fittedResponse C hm E C.free_open Set.Subset.rfl Q A seed).keepsJoins_of_family_eq rfl⟩
    lifts := ?_ }
  intro R Q hQ ι A old _ covers rooms taylor atoms order μ
  obtain ⟨K, H, shapes, S, selected⟩ := angularFamily R Q hQ ι A old covers rooms taylor atoms μ
  refine ⟨K, H, shapes, fun points anchor small far domains atomDomains _occurrences nonreal angular reference => ?_⟩
  obtain ⟨data, U, family, tags, nextRooms, rootTags, validTags, certificate, nextCovers, free,
    values, references, atomBandTags, ordinary, bandSample, nextAnchor, ready, common, jetsBound,
    error, polylog, buffer, bands, supply, history, growth, historyState⟩ :=
    selected points anchor small far domains atomDomains nonreal angular reference
  obtain ⟨L, kept, incident, request, Lrooms, _, zero, affine⟩ :=
    initialChart_liftOfSelectedFamily (D := D) A old atoms points K S data U certificate rfl
      order family nextCovers nextRooms
      (initialChartFittedPlan_chart C E hm C.free_open Set.Subset.rfl R)
      free values references tags rootTags validTags atomBandTags ordinary bandSample nextAnchor
      ready common jetsBound error
      polylog buffer supply history
      (fun i => by rw [historyState]; rfl) (fun i => by rw [historyState]; rfl)
      (fun i => by rw [historyState]; rfl)
  refine ⟨L, request, Lrooms, trivial, ⟨?_, ?_⟩, zero, affine⟩
  · rw [kept]
    exact growth
  · intro i sign j hz
    rw [incident i]
    exact bands i sign j hz

private theorem initialChartRoomData_laws_of_angularFamily {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    (angularFamily : initialChartSelectedAngularFamily C hm E) :
    let D := initialChartRoomData C hm E
    Nonempty (RoomComplexPathSupply _ D) ∧
      CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains D.uniform_forward_anchors := by
  exact ⟨⟨initialChartRoomPathSupply C hm E angularFamily⟩,
    initialChartRoomData_startRestrictions C hm E, initialChartRoomData_rebaseDomains C hm E⟩

/-- The selected angular families give the constant field's complex datum law
on the refined chart. The fitted availability supplies the anchor growth.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,108–133,663–694,1107–1124. -/
theorem initialChartCore_complexDatumLaw_of_angularFamily {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    (angularFamily : initialChartSelectedAngularFamily C hm E) :
    ComplexDatumLaw (initialChartCore C hm E C.freeDomain C.free_open subset_rfl) := by
  obtain ⟨supply, starts, rebases⟩ :=
    initialChartRoomData_laws_of_angularFamily C hm E angularFamily
  exact ⟨initialChartRoomData C hm E, supply, starts, rebases,
    InitialChartData.fittedAvailability_growth C hm E C.free_open subset_rfl⟩

#print axioms forwardFreeRoom_of_positive
#print axioms initialChartCore_complexDatumLaw_of_angularFamily

end Hilbert16.LocalElimination
