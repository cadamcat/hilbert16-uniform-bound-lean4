import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowGaps
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameRoom
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.RoomWindowGaps
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedWindowRoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowRoomTrials
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The solved frame lead at a fixed working class -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth

/-- The window service with growth also supplies the rooms and exact
physical starts at its original lead. -/
theorem WindowServesGrowingRoomsAt.roomsAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Z : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near : Set (ComplexSpace n)} {depth : RayDepth Z} {jets : ℕ} {R : PacketRequest m n k b} {side lead : ℝ}
    (service : WindowServesGrowingRoomsAt Z mark order power near depth jets R side lead) :
    WindowServesRoomsAt Z mark order power near depth jets R side lead := by
  intro n₁ b₁ R₁ ι A sides joins jet taylor angular explicit inner less powers window X held fit starts
  obtain ⟨far, _, D, common, _, D0, admitted, _⟩ :=
    service A sides joins jet taylor angular explicit inner less powers X held fit starts
  exact ⟨far, common, D, D0, admitted⟩

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- At one working class the numerical lead and the prepared reserve
are fixed before the backstep. Only the literal reading cut and the
longer request are recomputed at the actual backstep.
Source: `02-flags.tex:288–407,581–774`; `04-calculus.tex:46–127,223–241,795–855,905–1004`. -/
theorem roomChart_windowServesWithPreparedCut (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (base : PacketRequest m n k b) {V : Set (Space n)} {joinG : Fin m → ℝ} {jetsG : ℕ}
    {lead reserve : ℝ} (lead0 : 0 ≤ lead) (nonnegative : 0 ≤ reserve)
    (joinG0 : ∀ j, 0 < joinG j ∧ 4 * base.maximumJoinEpsilon j ≤ joinG j)
    (gaps : ∀ actual : PacketRequest m n k b, base.SameBeforeCeiling actual →
      (∀ j, actual.maximumJoinEpsilon j ≤ base.maximumJoinEpsilon j) → ∃ sideG : ℝ,
      G.PreparedRoomWindowGapsAtCut σ
        ((roomOldRequest actual).withBackstep (actual.backstep + (lead + reserve + 1) + 2)
          (roomOldRequest_backstep_le actual (by linarith)))
        (max G.order (max 24 actual.taylorOrder)) (max 24 actual.taylorOrder)
        (actual.backstep + lead + 2) V sideG joinG jetsG lead reserve nonnegative)
    {ρ : ℝ} (ρ0 : 0 < ρ)
    (roomInside : ∀ x : Space n, complexify x ∈ (concentricRoom b ρ0).larger → x ∈ V ∩ σ.ordinary)
    {nearP : Set (ComplexSpace n)}
    (backgrounds : WindowBackgroundsIn Z nearP
      (max base.jetOrder jetsG + max base.taylorOrder jetsG + max 24 base.taylorOrder + 7 + 1)) :
    WindowServesRoomsWith Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
      basePower (nearP ∩ (concentricRoom b ρ0).larger) (G.firstRayDepth Z)
      (max (max backgrounds.jets 2) (max 2 (max base.jetOrder jetsG + max base.taylorOrder jetsG + max 24 base.taylorOrder + 7))) base := by
  refine ⟨lead + reserve + 1 + 1, by linarith, fun actual same caps => ?_⟩
  obtain ⟨sideG, read⟩ := gaps actual same caps
  have joins (j : Fin m) : 0 < joinG j ∧ (j ∈ Finset.univ → 4 * actual.maximumJoinEpsilon j ≤ joinG j) :=
    ⟨(joinG0 j).1, fun _ => (mul_le_mul_of_nonneg_left (caps j) (by norm_num)).trans (joinG0 j).2⟩
  have backgroundActual : WindowBackgroundsIn Z nearP
      (max actual.jetOrder jetsG + max actual.taylorOrder jetsG + max 24 actual.taylorOrder + 7 + 1) := by
    rw [same.jetOrder, same.taylorOrder]
    exact backgrounds
  obtain ⟨side, paid⟩ := G.roomChart_windowServesAtPreparedCut anchors weight0 σ slot bgCover logCover baseGt baseLe
    actual lead0 joins nonnegative read ρ0 roomInside backgroundActual
  have jetsCongr {J J' : ℕ} (eq : J = J') (A : WindowBackgroundsIn Z nearP J)
      (B : WindowBackgroundsIn Z nearP J') : A.jets = B.jets := by
    cases eq
    rfl
  have orderEq : backgroundActual.jets = backgrounds.jets :=
    jetsCongr (by rw [same.jetOrder, same.taylorOrder]) backgroundActual backgrounds
  refine ⟨side, ?_⟩
  rw [← orderEq, ← same.jetOrder, ← same.taylorOrder]
  exact WindowServesGrowingRoomsAt.roomsAt paid

end SheetGraph

#print axioms WindowServesGrowingRoomsAt.roomsAt
#print axioms SheetGraph.roomChart_windowServesWithPreparedCut

end Hilbert16.CleanRoom
