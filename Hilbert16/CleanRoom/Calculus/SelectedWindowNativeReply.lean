import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.BranchTubes
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.PreparedWindowSelectedEquationReads
import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.SelectedBoundedReplyRead
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowComparisonNativeGraph
import Hilbert16.CleanRoom.Calculus.WindowPathServingFromNative
import Hilbert16.CleanRoom.Calculus.WindowPreparedComparison
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The recorded comparison from selected bounded angular replies
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,795–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {D : PacketData K} {P : RoomComplexPathSupply K D}
  {R Q : PacketRequest m n k b} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {power lead : ℝ}

/-- The weighted bands and seams of a bounded reply are read at the
literal restriction of the selected earlier chart family. The datum
admits that longer family at the selected plan.
Source: `02-flags.tex:597–617,659–697`; `04-calculus.tex:42–77,795–869`. -/
theorem RepliesAfterUsing.selectedWindowEquationRead_of_admission {cut : CleanupTruncations K R} {total : ℝ}
    (reply : RepliesAfterUsing .bounded D P mark Q R cut lead) (full : FullForwardData D)
    (carrier : ∀ {ι : Type} (B : ControlledPacketTests F b
        ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)) ι),
      ChartCarries C power B → D.carrier.Carries B) (pad : lead + D.familyReserve Q ≤ total) :
    AngularPreparedWindowReadsLed K C power mark R (D.plan Q).working
      (D.familyReserve Q) (D.familyReserve_nonnegative Q) total := by
  apply angularPreparedWindowReads_of_selectedReply pad
  intro ι B A seed controls reads angular carries within marks rates
  have fit := (D.plan Q).working.refines_familyAdmission (D.familyReserve_nonnegative Q)
  have carried := carrier B carries
  have admission : D.Admits Q A :=
    ⟨ControlledPacketTests.InAngularRooms.of_refines fit reads angular,
      CarriedFamily.weaken carried fit reads,
      ⟨D.familyReserve_nonnegative Q, ⟨⟨B, ⟨angular, carried⟩, reads⟩⟩⟩⟩
  obtain ⟨O, keeps, bounds, _⟩ := reply.on_boundedFamily full A seed within admission marks rates
  exact ⟨O, keeps, bounds⟩

/-- Full chart carriage in particular admits the earlier family of
the selected equation plan. -/
theorem RepliesAfterUsing.selectedWindowEquationRead {cut : CleanupTruncations K R} {total : ℝ}
    (reply : RepliesAfterUsing .bounded D P mark Q R cut lead) (full : FullForwardData D)
    (carrier : CarriedOn D C power) (pad : lead + D.familyReserve Q ≤ total) :
    AngularPreparedWindowReadsLed K C power mark R (D.plan Q).working
      (D.familyReserve Q) (D.familyReserve_nonnegative Q) total :=
  reply.selectedWindowEquationRead_of_admission full (fun _ held => carrier.carries held) pad

#print axioms RepliesAfterUsing.selectedWindowEquationRead_of_admission
#print axioms RepliesAfterUsing.selectedWindowEquationRead

section Square

open JointGrowth

variable {T₀ : Type} {n₀ q : ℕ} {u : Space q} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
  {problem : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem problem}
  {W : WideChart S.context} {markWide : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- Use the exact finite word request to select each equation's native
bounded angular answer at its unchanged retained angles. -/
theorem nativeWindowEquationSelections_of_admittedPreparedReplies
    (words : ℕ) {power : ℝ} (initialAngles : Fin m → ℝ) (initial0 : ∀ j, 0 < initialAngles j)
    (datum : ∀ c, PacketData (S.tuple.core c)) (supply : ∀ c, RoomComplexPathSupply (S.tuple.core c) (datum c))
    (full : ∀ c, FullForwardData (datum c))
    (carrier : ∀ c (Q : PacketRequest m (n + q) k (Fin.append b u)) {ι : Type}
        (B : ControlledPacketTests F (Fin.append b u)
          (((datum c).plan Q).working.familyAdmission ((datum c).familyReserve Q)
            ((datum c).familyReserve_nonnegative Q)) ι),
      ChartCarries W.chart power B → (datum c).carrier.Carries B)
    (native : ∀ c, SelectedBoundedPreparedRepliesInReservedClasses (datum c) (supply c) markWide) :
    NativeWindowEquationSelections S W markWide power words := by
  intro c
  let initial := windowWordRequest m k (Fin.append b u) words 0 0 Finset.univ initial0
  have germ : OrdinaryRequirementsAtGerm initial := by
    intro U impossible
    change U ∈ ([] : List (Set (ComplexSpace (n + q)))) at impossible
    simp at impossible
  have gaps : GapTransitionsAtBands initial := by
    intro sign j
    exact wordRequest_gaps (m := m) (k := k) (c := Fin.append b u) (N := words) (β := 0)
      (held := Finset.univ) initial0 sign j (Finset.mem_univ j)
  obtain ⟨needed, lead, lead0, chooseWorking⟩ := native c initial germ gaps initial.derivatives
  refine ⟨needed, fun paid large => ?_⟩
  let prototype := windowWordRequest m k (Fin.append b u) words paid 0 Finset.univ initial0
  have keeps : KeepsLabels initial prototype :=
    ⟨rfl, rfl, rfl, fun _ hw => hw, rfl, rfl, Nat.zero_le _, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨key, _, cap, _, _, positiveCap, answer⟩ :=
    chooseWorking prototype keeps (fun _ hw => hw) large large
  let total := lead + max key.2 0
  refine ⟨key.1, cap, total, positiveCap, add_nonneg lead0 (le_max_right _ _), fun β angles positive below => ?_⟩
  let Q := windowWordRequest m k (Fin.append b u) words paid β Finset.univ positive
  have same : prototype.SameBeforeCeiling Q :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, prepared, _, _, _, refines, retained, _, _, classOfReply, _, reply⟩ :=
    answer Q same (fun j _ => below j)
  have pad : lead + (datum c).familyReserve prepared ≤ total := by
    dsimp only [total]
    linarith [classOfReply.2]
  refine ⟨((datum c).plan prepared).working, refines, classOfReply.1, fun j => retained j (Finset.mem_univ j), ?_⟩
  exact ⟨(datum c).familyReserve prepared, (datum c).familyReserve_nonnegative prepared,
    (le_add_of_nonneg_left lead0).trans pad, reply.selectedWindowEquationRead_of_admission (full c) (carrier c prepared) pad⟩

/-- Use the exact finite word request to select each equation's native
bounded angular answer at its unchanged retained angles. -/
theorem nativeWindowEquationSelections_of_boundedPreparedReplies
    (words : ℕ) {power : ℝ} (initialAngles : Fin m → ℝ) (initial0 : ∀ j, 0 < initialAngles j)
    (datum : ∀ c, PacketData (S.tuple.core c)) (supply : ∀ c, RoomComplexPathSupply (S.tuple.core c) (datum c))
    (full : ∀ c, FullForwardData (datum c)) (carrier : ∀ c, CarriedOn (datum c) W.chart power)
    (native : ∀ c, SelectedBoundedPreparedRepliesInReservedClasses (datum c) (supply c) markWide) :
    NativeWindowEquationSelections S W markWide power words :=
  nativeWindowEquationSelections_of_admittedPreparedReplies words initialAngles initial0 datum supply full
    (by
      intro c R ι B held
      exact (carrier c).carries held) native

#print axioms nativeWindowEquationSelections_of_admittedPreparedReplies
#print axioms nativeWindowEquationSelections_of_boundedPreparedReplies


/-- The selected native replies serve the pair of finite word sets for
every bounded demand of the comparison. -/
theorem SheetGraph.windowPathServed_of_boundedPreparedReplies
    {X : WideSquare S W} {L : OrdinaryImplicitLimit problem} {weight : ℝ} (G : SheetGraph X L weight)
    {broad identify : ℕ} (broad0 : G.order + 3 ≤ broad) (identify0 : broad ≤ identify)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frameCap : Fin m → ℝ) (frameCap0 : ∀ j, 0 < frameCap j)
    (frame : ∀ R : PacketRequest m (n + q) k (Fin.append b u), (∀ j, R.maximumJoinEpsilon j ≤ frameCap j) →
      ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
        WindowServesRoomsWith W.chart G.old G.order G.power near depth jets R)
    (datum : ∀ c, PacketData (S.tuple.core c)) (supply : ∀ c, RoomComplexPathSupply (S.tuple.core c) (datum c))
    (full : ∀ c, FullForwardData (datum c)) (carrier : ∀ c, CarriedOn (datum c) W.chart G.power)
    (native : ∀ c, SelectedBoundedPreparedRepliesInReservedClasses (datum c) (supply c) G.old) :
    WindowPathServed G.graph broad identify G.comparisonMarking := by
  exact G.windowPathServed_of_nativeSelections broad0 identify0 weight0 frameCap frameCap0 frame
    (fun words => nativeWindowEquationSelections_of_boundedPreparedReplies words frameCap frameCap0
      datum supply full carrier native)

#print axioms SheetGraph.windowPathServed_of_boundedPreparedReplies

/-- The native selected replies supply the solver comparison at the
orders fixed by the old chart and equation coherences. -/
theorem SheetGraph.windowComparisonGraph_of_boundedPreparedReplies
    {X : WideSquare S W} {L : OrdinaryImplicitLimit problem} {weight : ℝ} (G : SheetGraph X L weight)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frameCap : Fin m → ℝ) (frameCap0 : ∀ j, 0 < frameCap j)
    (frame : ∀ R : PacketRequest m (n + q) k (Fin.append b u), (∀ j, R.maximumJoinEpsilon j ≤ frameCap j) →
      ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
        WindowServesRoomsWith W.chart G.old G.order G.power near depth jets R)
    (datum : ∀ c, PacketData (S.tuple.core c)) (supply : ∀ c, RoomComplexPathSupply (S.tuple.core c) (datum c))
    (full : ∀ c, FullForwardData (datum c)) (carrier : ∀ c, CarriedOn (datum c) W.chart G.power)
    (native : ∀ c, SelectedBoundedPreparedRepliesInReservedClasses (datum c) (supply c) G.old) :
    WindowComparisonGraph G.graph :=
  G.windowComparisonGraph_of_nativeSelections weight0 frameCap frameCap0 frame
    (fun words => nativeWindowEquationSelections_of_boundedPreparedReplies words frameCap frameCap0
      datum supply full carrier native)

#print axioms SheetGraph.windowComparisonGraph_of_boundedPreparedReplies

/-- The selected scalar replies serve the recorded comparison with the
frame representative chosen separately for each finite request class. -/
theorem SheetGraph.windowComparisonGraph_of_boundedPreparedReplies_atFrameClasses
    {X : WideSquare S W} {L : OrdinaryImplicitLimit problem} {weight : ℝ} (G : SheetGraph X L weight)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (datum : ∀ c, PacketData (S.tuple.core c)) (supply : ∀ c, RoomComplexPathSupply (S.tuple.core c) (datum c))
    (full : ∀ c, FullForwardData (datum c)) (carrier : ∀ c, CarriedOn (datum c) W.chart G.power)
    (native : ∀ c, SelectedBoundedPreparedRepliesInReservedClasses (datum c) (supply c) G.old) :
    WindowComparisonGraph G.graph :=
  G.windowComparisonGraph_of_nativeFrameClasses weight0 frame
    (fun words => nativeWindowEquationSelections_of_boundedPreparedReplies words (fun _ => 1) (fun _ => one_pos)
      datum supply full carrier native)

#print axioms SheetGraph.windowComparisonGraph_of_boundedPreparedReplies_atFrameClasses

end Square

end Hilbert16.CleanRoom
