import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAdmittedMarkedHistories
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawEvaluationAtSample
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawRealAxisTests
import Hilbert16.CleanRoom.Tools.JointLawRetainedContinuation
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Lifts of the packet data of a frame through served tests

The tracked histories of the frame hold every served and tracked test of a first answer. An evaluated family in the
angular rooms, carried by the chart, with a left slack and thin first rooms, is lifted at the ready output request by
the served tests at its points: the lifted family is evaluated at the marks of its free paths, its histories are tracked
states, and the listed atoms keep their domains and germs at the points, since the frame is read at the marks.
Source: `03-separation.tex:78–112,142–172,1211–1287`; `04-calculus.tex:34–77,90–158,223–241,663–713,751–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply Hilbert16.FramePolynomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

/-- The rooms of packet data whose families in rooms are the angular families which its chart carries. -/
def carriedRooms (data : PacketData C)
    (rooms : ∀ R ι (A : ControlledPacketTests F b (data.plan R).working ι), A.InAngularRooms → data.carrier.Carries A →
      data.familyRooms R ι A) : SupplyRooms C data where
  holds R ι tests := (∃ p : AngularParameters m,
    (data.plan R).working.minimumSideWeight ≤ p.side ∧ ∀ i, (tests i).InAngularRoomsAt p) ∧
      ∃ A : ControlledPacketTests F b (data.plan R).working ι, A.test = tests ∧ data.carrier.Carries A
  family_of R ι A h := rooms R ι A h.1 (h.2.choose_spec.2.of_tests h.2.choose_spec.1)
  selected_angular _ _ A admission _ := ⟨admission.1, A, rfl, admission.2.1⟩

namespace OwnAnswers

variable {P : OwnAnswers V growth}

/-- The rooms of the frame datum. -/
abbrev frameRooms (S : RoomService V near) (regime : PacketRegimeWitness C) (within : P.FirstRoomsIn S)
    (later : (P.trackedHistories S regime within).LaterFamilies) (targets : (P.trackedHistories S regime within).TargetFamilies)
    (probes : (P.trackedHistories S regime within).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan) :
    SupplyRooms C ((P.trackedHistories S regime within).datum regime later targets probes order coherence) :=
  carriedRooms _ fun _ _ _ angular carried => ⟨angular, carried⟩

/-- A zero coordinate of all values of an ordinary test is a zero coordinate of the ordinary point. -/
theorem zero_point {N : ℕ} (T : OrdinaryTest n b N) {j : Fin n} (zero : ∀ z, T.value z j = 0) : b j = 0 := by
  have limit := (continuous_apply j).continuousAt.tendsto.comp T.return_to_germ
  simp only [Function.comp_def, zero] at limit
  exact_mod_cast tendsto_nhds_unique limit tendsto_const_nhds

set_option maxHeartbeats 4000000 in
/-- Transfer a tracked interpolation at the marked determination to the
original atom list. Each selected member carries its own path state
and its admission to the frame, including any earlier reserve.
Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:34–77,223–241,663–817`. -/
theorem markedLift_of_tracked {data : PacketData C}
    (rooms : SupplyRooms C data) (accepts : DatumEvaluationRooms C data)
    (atMarks : ReadsAtMarks V.carrier V.mark C) (main : TerminalMarksFree C.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))
    (again : ∀ R {κ : Type} (B : ControlledPacketTests F b (data.plan R).working κ) (G : ∀ i, PacketEvaluation C (B.test i)),
      MarkedHistories (data := data) V.mark R B G → accepts.accepts R κ B G)
    (R Q : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (data.plan Q).working ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (coh : data.coherenceOrder + 2 ≤ (data.plan Q).working.taylorOrder)
    (angular : A.InAngularRooms) (carried : V.carrier.Carries A)
    (atoms : List (PacketAtom C)) (jetsR : data.coherenceOrder ≤ (data.plan R).working.jetOrder)
    (μ : VanishingModulus)
    (empty : ∀ z, z ∈ (data.plan R).comparisons → False)
    (supply : PacketPathSupply C data) (served : CarriedHistories data supply)
    (labels : AvailabilityLabelGrowth supply data.uniform_forward_anchors.growthBound)
    (record : ∀ (B : ControlledPacketTests F b (data.plan R).working ι)
      (G : ∀ i, PacketEvaluation C (B.test i)), DifferentiatedPacketBounds B G →
      TrackedMembers V near growth B G →
      ∃ history : ι → supply.History, ∀ i, (supply.state (history i)).request = (data.plan R).working ∧
        HEq ((supply.state (history i)).family.test ()) (B.test i) ∧
        ((supply.state (history i)).evaluation ()).lift = (G i).lift)
    (K : ComplexPathLiftControl) (Hl : RateThreshold m)
    (namesL : ∀ e ∈ Hl.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (lifted :
          ∀ points : ι → ℂ, (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
            (∀ i, Hl.Ready (A.test i).path (points i).re) →
            (∀ i j e, 0 < e → e ≤ (data.plan Q).working.taylorOrder →
              ‖realJet e (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re‖ ≤ μ.value (points i).re) →
            (∀ i, (points i).im ≠ 0) →
            (∀ i, ∃ sign band, points i ∈ ((A.test i).geometry.room sign band).domain) →
            (∀ i, complexify ((A.test i).ordinary.real_reference (points i).re) ∈ (data.plan R).working.ordinary.smaller) →
            ∃ (B : ControlledPacketTests F b (data.plan R).working ι) (E : ∀ i, PacketEvaluation C (B.test i)),
              Nonempty (DifferentiatedPacketBounds B E) ∧ TrackedMembers V near growth B E ∧ data.Admits R B ∧
              B.commonBound ≤ K.constant ∧ (∀ L u, (B.smallJets L).value u ≤ (K.smallJets L).value u) ∧
              (∀ u, B.geometry_error.value u ≤ K.geometryError.value u) ∧
              (∀ i, (B.test i).geometry.polylogPower ≤ K.polylogPower) ∧
              (∀ i, (B.test i).geometry.bufferPower ≤ K.bufferPower) ∧
              ∀ i, (B.test i).path.freeLog = (A.test i).path.freeLog ∧ (B.test i).path.domain = univ ∧
                points i ∈ (B.test i).ordinary.domain ∧
                (B.test i).ordinary.value (points i) = (A.test i).ordinary.value (points i) ∧
                (∀ e ≤ (data.plan Q).working.taylorOrder - 2, ∀ j,
                  realJet e (fun u => ((B.test i).ordinary.real_reference u j : ℂ)) (points i).re =
                    realJet e (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re) ∧
                (B.test i).workingAnchor ≤ (points i).re ∧ B.threshold.Ready (B.test i).path (points i).re ∧
                (∀ sign j, points i ∈ ((A.test i).geometry.room sign j).domain →
                  points i ∈ ((B.test i).geometry.room sign j).domain) ∧
                (∀ (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
                  ∀ z, OrdinaryConstraint b M ((B.test i).ordinary.value z)) ∧
                ∀ u : ℝ, (B.test i).ordinary.value u = complexify ((B.test i).ordinary.real_reference u)) :
    ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ, SamplePoints (data := data) R A E atoms μ H points →
        MarkedLift V.mark rooms accepts R A E atoms points K := by
  obtain ⟨far, commonFar, atFree⟩ := atMarks A angular carried fun i => (E i).flag
  refine ⟨K, ⟨Hl.comparisons ++ far.comparisons⟩, fun d held => ?_, fun points sp => ?_⟩
  · rcases List.mem_append.mp held with held | held
    · exact namesL d held
    · exact (commonFar d held).mem_threshold A
  obtain ⟨B, G, ⟨bounds⟩, tracked, admission, cB, cS, cG, cP, cBuf, facts⟩ := lifted points sp.anchor
    (fun i d held => sp.ready i d (List.mem_append_left _ held)) sp.jets sp.nonreal sp.incident sp.ordinary
  obtain ⟨stored, report⟩ := record B G bounds tracked
  let E' (i : ι) : PacketEvaluation C (B.test i) := evaluationAtSample main backgrounds (G i) (E i)
  have liftE (i : ι) : (E' i).lift = (G i).lift := rfl
  have marksB (i : ι) : (G i).lift = V.mark (A.test i).path.freeLog := by
    rw [tracked.lifts i, (facts i).1]
  have input (i : ι) : (B.test i).input (points i) = (A.test i).input (points i) := by
    unfold PacketTest.input
    rw [(facts i).2.2.2.1, (facts i).1]
  have reads (i : ι) (a : PacketAtom C) (ha : a ∈ atoms) := evaluationAtSample_reads main backgrounds (G i) (E i) a
    (fun sign j uses => by
      rw [marksB i]
      exact (atFree i sign j (points i) (band_of_occurrence (sp.inside i a ha) (sp.occurs i a ha) uses)
        fun d held => sp.ready i d (List.mem_append_right _ held)).atom a uses)
    (input i).symm (facts i).2.2.1 (by rw [(facts i).2.1]; exact mem_univ _) (facts i).2.2.2.2.2.2.2.1
    (sp.inside i a ha)
  let L : ComplexPacketLiftFamily (D := data) A E atoms points K := {
    request := R
    family := B
    evaluation := E'
    covers := fun z held => (empty z held).elim
    order := jetsR
    supply := supply
    history := stored
    history_request := fun i => (report i).1
    history_test := fun i => (report i).2.1
    history_lifts := fun i => (report i).2.2
    freeLog := fun i => (facts i).1
    jets := fun i => ⟨(facts i).1.symm, (facts i).2.2.2.1.symm, fun a low j =>
      ((facts i).2.2.2.2.1 a (by change a ≤ data.coherenceOrder at low; omega) j).symm⟩
    input := input
    anchor := fun i => (facts i).2.2.2.2.2.1
    ready := fun i => (facts i).2.2.2.2.2.2.1
    common_bound := cB
    small_jets := cS
    geometry_error := cG
    polylog_bound := cP
    buffer_bound := cBuf
    domains := fun i a ha => (reads i a ha).1
    germs := fun i a ha => (reads i a ha).2 }
  -- the real references of the lifted tests are their values on the real axis
  have axis (i : ι) (u : ℝ) : (B.test i).ordinary.value u = complexify ((B.test i).ordinary.real_reference u) :=
    (facts i).2.2.2.2.2.2.2.2.2 u
  have realZero (i : ι) (j : Fin n) (zero : ∀ z, (B.test i).ordinary.value z j = 0) (u : ℝ) :
      (B.test i).ordinary.real_reference u j = 0 := by
    have h := congrFun (axis i u) j
    rw [zero] at h
    have h' : (0 : ℂ) = ((B.test i).ordinary.real_reference u j : ℂ) := h
    exact_mod_cast h'.symm
  have realAffine (i : ι) (d : ℕ) (M : Fin d → Fin n → ℝ)
      (held : ∀ z, OrdinaryConstraint b M ((B.test i).ordinary.value z)) (u : ℝ) :
      OrdinaryConstraint b M (fun j => ((B.test i).ordinary.real_reference u j : ℂ)) := by
    have h := held u
    rw [axis i u] at h
    exact h
  have markedB : MarkedHistories (data := data) V.mark R B E' :=
    ⟨fun i => (liftE i).trans (tracked.lifts i), tracked.angular, admission.2.1, realZero, realAffine,
      supply, stored, served, labels, report⟩
  have constraints (i : ι) (d : ℕ) (M : Fin d → Fin n → ℝ)
      (held : ∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) :
      (∀ z, OrdinaryConstraint b M ((B.test i).ordinary.value z)) ∧
        ∀ u, OrdinaryConstraint b M (fun j => ((B.test i).ordinary.real_reference u j : ℂ)) :=
    ⟨(facts i).2.2.2.2.2.2.2.2.1 d M held, realAffine i d M ((facts i).2.2.2.2.2.2.2.2.1 d M held)⟩
  have zeros (i : ι) (j : Fin n) (old : ∀ z, (A.test i).ordinary.value z j = 0) :
      (∀ z, (B.test i).ordinary.value z j = 0) ∧ ∀ u, (B.test i).ordinary.real_reference u j = 0 := by
    have point := zero_point (A.test i).ordinary old
    let M : Fin 1 → Fin n → ℝ := fun _ => Pi.single (M := fun _ : Fin n => ℝ) j 1
    have sum (w : ComplexSpace n) : ∑ x, ((M 0 x : ℝ) : ℂ) * (w x - (b x : ℂ)) = w j - (b j : ℂ) := by
      rw [Finset.sum_eq_single j (fun x _ ne => by
        change (((Pi.single (M := fun _ : Fin n => ℝ) j 1) x : ℝ) : ℂ) * _ = 0
        rw [Pi.single_eq_of_ne ne, Complex.ofReal_zero, zero_mul]) (fun h => (h (Finset.mem_univ _)).elim)]
      change (((Pi.single (M := fun _ : Fin n => ℝ) j 1) j : ℝ) : ℂ) * _ = _
      rw [Pi.single_eq_same, Complex.ofReal_one, one_mul]
    have row (w : ComplexSpace n) : OrdinaryConstraint b M w ↔ w j = 0 := by
      constructor
      · intro h
        have h0 := h 0
        rw [sum, point, Complex.ofReal_zero, sub_zero] at h0
        exact h0
      · intro h e
        have e0 : e = 0 := Subsingleton.elim _ _
        subst e0
        rw [sum, point, Complex.ofReal_zero, sub_zero]
        exact h
    have values : ∀ z, (B.test i).ordinary.value z j = 0 := fun z =>
      (row _).mp ((facts i).2.2.2.2.2.2.2.2.1 1 M (fun w => (row _).mpr (old w)) z)
    exact ⟨values, realZero i j values⟩
  exact ⟨L, rfl, rooms.selected_angular
    R ι B admission (fun i => (E' i).flag), again R B E' markedB,
    ⟨labels, fun i sign j here => (facts i).2.2.2.2.2.2.2.1 sign j here⟩, served,
    fun i => (liftE i).trans (marksB i), zeros, constraints⟩

#print axioms markedLift_of_tracked

set_option maxHeartbeats 4000000 in
/-- An evaluated family in the angular rooms, carried by the chart, explicit from its cuts, with a left slack and thin
first rooms, of a request whose backstep is beyond a bound fixed with the output, is
lifted at the ready output request by served and tracked tests, at the marks of its free paths. The jets of the members
at the points are bounded by the modulus of the sample points, so no slowness on the whole forward range is asked.
Source: `03-separation.tex:78–112,142–172,1211–1287`; `04-calculus.tex:34–77,90–158,223–241,663–713,751–817`. -/
theorem frame_thinLiftsWith (S : RoomService V near) (regime : PacketRegimeWitness C) (within : P.FirstRoomsIn S)
    (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder) {depth : RayDepth V.chart}
    (atMarks : ReadsAtMarks V.carrier V.mark C) (main : TerminalMarksFree C.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))
    (later : (P.trackedHistories S regime within).LaterFamilies) (targets : (P.trackedHistories S regime within).TargetFamilies)
    (probes : (P.trackedHistories S regime within).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (accepts : DatumEvaluationRooms C ((P.trackedHistories S regime within).datum regime later targets probes order coherence))
    (again : ∀ R {κ : Type} (B : ControlledPacketTests F b (P.plan R).working κ) (G : ∀ i, PacketEvaluation C (B.test i)),
      MarkedHistories (data := (P.trackedHistories S regime within).datum regime later targets probes order coherence)
        V.mark R B G → accepts.accepts R κ B G) :
    ∃ jets₂ : ℕ, ∀ (R : PacketRequest m n k b) {jets₁ : ℕ},
      ServesRoomsOwn V.chart V.mark V.order V.power near depth jets₁ (P.answers.working (P.first R)) →
      ∃ (side back : ℝ), (P.plan R).working.backstep ≤ back ∧ ∀ (Q : PacketRequest m n k b) {ι : Type}
        (A : ControlledPacketTests F b (P.plan Q).working ι) (E : ∀ i, PacketEvaluation C (A.test i)),
        max jets₂ (2 * jets₁ + 2) ≤ (P.plan Q).working.jetOrder →
        max jets₂ (2 * jets₁ + 2) ≤ (P.plan Q).working.taylorOrder →
        side ≤ (P.plan Q).working.minimumSideWeight →
        (∀ j, 2 * (P.plan Q).working.maximumJoinEpsilon j ≤ (P.plan R).working.maximumJoinEpsilon j) →
        back < (P.plan Q).working.backstep → 12 ≤ (P.plan Q).working.taylorOrder →
        order + 2 ≤ (P.plan Q).working.taylorOrder → A.InAngularRooms → V.carrier.Carries A →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - (P.plan Q).working.backstep)) → SlackThinRooms depth A →
        ∀ atoms : List (PacketAtom C), order ≤ (P.plan R).working.jetOrder → ∀ μ : VanishingModulus,
          ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
            (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∀ points : ι → ℂ, SamplePoints (data := (P.trackedHistories S regime within).datum regime later targets probes
                order coherence) R A E atoms μ H points →
              MarkedLift V.mark (frameRooms S regime within later targets probes order coherence) accepts R A E atoms
                points K := by
  let Hs := P.trackedHistories S regime within
  obtain ⟨jets₂, liftW⟩ := exists_servedLiftWithAt S (depth := depth) regime P.answers
  refine ⟨jets₂, fun R {jets₁} serves => ?_⟩
  obtain ⟨side, back, backLe, lift⟩ := liftW (P.first R) serves (within.1 R) (orders R)
  refine ⟨side, back, backLe,
    fun Q ι A E jetQ taylorQ sideQ joinsQ backQ twelve coh angular carried explicit thin atoms jetsR μ => ?_⟩
  obtain ⟨K, Hl, namesL, lifted⟩ := lift A jetQ taylorQ sideQ joinsQ backQ twelve (V.carrier_carries.mp carried) explicit
    angular thin μ
  refine markedLift_of_tracked (near := near) (growth := growth)
    (frameRooms S regime within later targets probes order coherence) accepts
    atMarks main backgrounds again R Q A E coh angular carried atoms jetsR μ
    (fun _ held => (List.not_mem_nil held).elim) Hs.supply Hs.carried Hs.labels ?_ K Hl namesL ?_
  · intro B G bounds tracked
    exact ⟨fun i => (TrackedState.ofMember (P.first R) bounds tracked i : TrackedState near P.answers),
      fun _ => ⟨rfl, HEq.rfl, rfl⟩⟩
  · intro points anchor far slow nonreal incident ordinary
    obtain ⟨B, G, bounds, tracked, facts⟩ := lifted points anchor far slow nonreal incident ordinary
    have carriedB : V.carrier.Carries B := by
      obtain ⟨O, box, rays⟩ := tracked.strips
      obtain ⟨p, -, high, power⟩ := tracked.power
      exact V.carrier_carries.mpr ⟨tracked.rules, fun i => (power i).trans_le high, rays.references, tracked.taylor⟩
    exact ⟨B, G, bounds, tracked, (familyAdmittedAt_zero _ B).mpr ⟨tracked.angular, carriedB⟩, facts⟩

#print axioms frame_thinLiftsWith

/-- An evaluated family in the angular rooms, carried by the chart, explicit from its cuts, with a left slack and thin
first rooms, of a request whose backstep is beyond a bound fixed with the output, is
lifted at the ready output request by served and tracked tests, at the marks of its free paths, at some number of jets.
Source: `03-separation.tex:78–112,142–172,1211–1287`; `04-calculus.tex:34–77,90–158,223–241,663–713,751–817`. -/
theorem frame_thinLifts (S : RoomService V near) (regime : PacketRegimeWitness C) (within : P.FirstRoomsIn S)
    (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder) {depth : RayDepth V.chart}
    (serve : ∀ W : PacketRequest m n k b, S.Below W → ServesRoomsIn V.chart V.mark V.order V.power near depth W)
    (atMarks : ReadsAtMarks V.carrier V.mark C) (main : TerminalMarksFree C.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))
    (later : (P.trackedHistories S regime within).LaterFamilies) (targets : (P.trackedHistories S regime within).TargetFamilies)
    (probes : (P.trackedHistories S regime within).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (accepts : DatumEvaluationRooms C ((P.trackedHistories S regime within).datum regime later targets probes order coherence))
    (again : ∀ R {κ : Type} (B : ControlledPacketTests F b (P.plan R).working κ) (G : ∀ i, PacketEvaluation C (B.test i)),
      MarkedHistories (data := (P.trackedHistories S regime within).datum regime later targets probes order coherence)
        V.mark R B G → accepts.accepts R κ B G)
    (R : PacketRequest m n k b) :
    ∃ (jets : ℕ) (side back : ℝ), (P.plan R).working.backstep ≤ back ∧ ∀ (Q : PacketRequest m n k b) {ι : Type}
      (A : ControlledPacketTests F b (P.plan Q).working ι) (E : ∀ i, PacketEvaluation C (A.test i)),
      jets ≤ (P.plan Q).working.jetOrder → jets ≤ (P.plan Q).working.taylorOrder →
      side ≤ (P.plan Q).working.minimumSideWeight →
      (∀ j, 2 * (P.plan Q).working.maximumJoinEpsilon j ≤ (P.plan R).working.maximumJoinEpsilon j) →
      back < (P.plan Q).working.backstep → 12 ≤ (P.plan Q).working.taylorOrder →
      order + 2 ≤ (P.plan Q).working.taylorOrder → A.InAngularRooms → V.carrier.Carries A →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - (P.plan Q).working.backstep)) → SlackThinRooms depth A →
      ∀ atoms : List (PacketAtom C), order ≤ (P.plan R).working.jetOrder → ∀ μ : VanishingModulus,
        ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
          (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
          ∀ points : ι → ℂ, SamplePoints (data := (P.trackedHistories S regime within).datum regime later targets probes
              order coherence) R A E atoms μ H points →
            MarkedLift V.mark (frameRooms S regime within later targets probes order coherence) accepts R A E atoms
              points K := by
  obtain ⟨side₀, lead₀, jets₁, lead0, families⟩ := serve _ (within.2 (P.first R))
  obtain ⟨jets₂, lifts⟩ := frame_thinLiftsWith S regime within orders atMarks main backgrounds later targets probes order
    coherence accepts again (depth := depth)
  obtain ⟨side, back, backLe, rest⟩ := lifts R (jets₁ := jets₁) ⟨side₀, lead₀, lead0, families⟩
  exact ⟨max jets₂ (2 * jets₁ + 2), side, back, backLe, rest⟩

#print axioms frame_thinLifts

end OwnAnswers

end Hilbert16.CleanRoom.JointGrowth
