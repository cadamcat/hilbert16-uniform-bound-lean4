import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowGaps
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedSlotWindowBackgrounds
import Hilbert16.CleanRoom.Calculus.SolvedWindowFrameClass
import Hilbert16.CleanRoom.Calculus.SolvedWindowGapsOfFrameClasses
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowRoomTrials
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Window frame service at the selected class of a solved slot -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- At the selected class of a solved request, the old chart and its native
replies provide the marked window service of the actual solved slot.
Source: `04-calculus.tex:46–77,223–241,663–694,795–869,927–1004`. -/
theorem roomChart_windowServesWithSelectedFrameClass (G : SheetGraph X L weight)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (request : PacketRequest m n k b) :
    ∃ (base : PacketRequest m n k b) (near : Set (ComplexSpace n)) (jets : ℕ),
      request.SameBeforeCeiling base ∧ IsOpen near ∧ complexify b ∈ near ∧
        WindowServesRoomsWith Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
          basePower near (G.firstRayDepth Z) jets base := by
  obtain ⟨cap, cap0, reserve, reserve0, V, join, jetsG, lead, lead0, opened, germ, join0, classes⟩ :=
    G.exists_preparedRoomWindowGaps_of_nativeFrameClasses σ request.taylorOrder weight0 frame native
  let realPart : ComplexSpace n → Space n := fun y i => (y i).re
  have realContinuous : Continuous realPart := continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
  have germ' : complexify b ∈ realPart ⁻¹' (V ∩ σ.ordinary) := ⟨germ, σ.ordinary_contains⟩
  obtain ⟨radius, radius0, fit⟩ :=
    Metric.isOpen_iff.mp ((opened.inter σ.ordinary_open).preimage realContinuous) _ germ'
  let ρ := radius / 2
  have ρ0 : 0 < ρ := half_pos radius0
  have twice : 2 * ρ = radius := by dsimp [ρ]; ring
  have roomInside (x : Space n) (inside : complexify x ∈ (concentricRoom b ρ0).larger) : x ∈ V ∩ σ.ordinary := by
    change complexify x ∈ Metric.ball (complexify b) (2 * ρ) at inside
    rw [twice] at inside
    exact fit inside
  have ordinaryGerm : complexify b ∈ (concentricRoom b ρ0).larger :=
    (concentricRoom b ρ0).closure_inside (subset_closure (concentricRoom b ρ0).contains_germ)
  let base := { request with maximumJoinEpsilon := cap, maximumJoinEpsilon_positive := cap0 }
  have same : request.SameBeforeCeiling base :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨angles, gaps⟩ := classes base rfl (fun _ => le_rfl)
  let J := max base.jetOrder jetsG + max base.taylorOrder jetsG + max 24 base.taylorOrder + 7 + 1
  obtain ⟨nearOld, openOld, germOld, oldBound⟩ := old J
  obtain ⟨nearP, localRoom, bounds⟩ := G.roomSlot_windowBackgrounds_of_open S.contextData.regime σ slot openOld germOld oldBound
  have serving := G.roomChart_windowServesWithPreparedCut S.contextData.regime weight0 σ slot bgCover logCover
    baseGt baseLe base lead0 reserve0 (fun j => ⟨join0 j, angles j⟩) gaps ρ0 roomInside bounds
  exact ⟨base, nearP ∩ (concentricRoom b ρ0).larger, _, same,
    localRoom.opened.inter (concentricRoom b ρ0).larger_open, ⟨localRoom.contains, ordinaryGerm⟩, serving⟩

#print axioms roomChart_windowServesWithSelectedFrameClass

/-- The wide solved chart supplies the marked window service of each
selected class at its prescribed side power. -/
theorem wideChartCore_windowServesWithSelectedFrameClass (G : SheetGraph X L weight)
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (request : PacketRequest m n k b) :
    ∃ (base : PacketRequest m n k b) (near : Set (ComplexSpace n)) (jets : ℕ),
      request.SameBeforeCeiling base ∧ IsOpen near ∧ complexify b ∈ near ∧
        WindowServesRoomsWith G.wideChartCore (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
          basePower near (G.firstRayDepth G.wideChartCore) jets base := by
  have bgCover (sign : Bool) (j l : Fin m) :
      LocalLiftedInclusion (solvedBackgrounds G sign j l) (G.wideChartCore.background sign j l) := by
    unfold solvedBackgrounds
    exact Stage.LocalLiftedInclusion.self _
  have logCover (sign : Bool) (j l : Fin m) :
      LocalLiftedInclusion (solvedLogarithms G sign j l) (G.wideChartCore.logarithm sign j l) := by
    unfold solvedLogarithms
    exact Stage.LocalLiftedInclusion.self _
  exact G.roomChart_windowServesWithSelectedFrameClass G.wideSheetRoom G.wideChartCore_roomSlot bgCover logCover
    baseGt baseLe weight0 frame native old request

#print axioms wideChartCore_windowServesWithSelectedFrameClass

end Hilbert16.CleanRoom.SheetGraph
