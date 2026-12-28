import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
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
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowGaps
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedSlotWindowBackgrounds
import Hilbert16.CleanRoom.Calculus.SolvedWindowFrameClass
import Hilbert16.CleanRoom.Calculus.SolvedWindowFrameOfClasses
import Hilbert16.CleanRoom.Calculus.SolvedWindowGapsOfFrameClasses
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowBoundedOrders
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowRoomTrials
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # A common ordinary room for solved window requests of fixed orders

The order of the vertical read is fixed before the request. The ordinary
room and the angle ceiling can then be chosen before the ordinary strip.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,223–241,663–694,795–869,927–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth

theorem JointGrowth.WindowBackgroundsIn.of_order_le {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {J J' : ℕ}
    (h : WindowBackgroundsIn C near J') (order : J ≤ J') : WindowBackgroundsIn C near J := by
  obtain ⟨jets, serve⟩ := h
  refine ⟨jets, ?_⟩
  intro n₁ b₁ R₁ ι A hj ht tuned O box compact fit range slow
  obtain ⟨K, far, positive, common, paid⟩ := serve A hj ht tuned O box compact fit range slow
  exact ⟨K, far, positive, common, fun i lower t later cut start ray ready l a low =>
    paid i lower t later cut start ray ready l a (low.trans order)⟩

namespace SheetGraph

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The fixed Taylor order and bound on jet order determine an ordinary room
and angle ceiling for the selected solved slot. The finitely many jet
orders give one trial order before the side power and numerical
controls are chosen. -/
theorem roomChart_windowServesAtOrders_atUniformJets_forPowers (G : SheetGraph X L weight)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (jetOrder taylorOrder : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ), (∀ j, 0 < cap j) ∧ RealNeighbourhood Z near ∧
      WindowBackgroundsIn Z near 7 ∧
      ∀ basePower : ℝ, 2 < basePower → basePower ≤ 2 + (min 4 G.outer - 2) / 3 →
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder = taylorOrder →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth Z) jets Q := by
  obtain ⟨cap, cap0, reserve, reserve0, V, join, jetsG, lead, lead0, opened, germ, join0, classes⟩ :=
    G.exists_preparedRoomWindowGaps_of_nativeFrameClasses σ taylorOrder weight0 frame native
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
  let J := max jetOrder jetsG + max taylorOrder jetsG + max 24 taylorOrder + 7 + 1
  obtain ⟨nearOld, openOld, germOld, oldBound⟩ := old J
  obtain ⟨nearP, localRoom, bounds⟩ := G.roomSlot_windowBackgrounds_of_open S.contextData.regime σ slot openOld germOld oldBound
  let requestOrder (j : Fin (jetOrder + 1)) : ℕ :=
    max j.val jetsG + max taylorOrder jetsG + max 24 taylorOrder + 7
  have forOrder (j : Fin (jetOrder + 1)) : requestOrder j + 1 ≤ J := by
    change max j.val jetsG + max taylorOrder jetsG + max 24 taylorOrder + 7 + 1 ≤ J
    dsimp only [J]
    have bound := max_le_max (Nat.le_of_lt_succ j.isLt) (le_refl jetsG)
    omega
  let backgroundsAt (j : Fin (jetOrder + 1)) := bounds.of_order_le (forOrder j)
  let jetsAt (j : Fin (jetOrder + 1)) :=
    max (max (backgroundsAt j).jets 2) (max 2 (requestOrder j))
  refine ⟨cap, nearP ∩ (concentricRoom b ρ0).larger, Finset.univ.sup jetsAt, cap0,
    ⟨localRoom.opened.inter (concentricRoom b ρ0).larger_open, ⟨localRoom.contains, ordinaryGerm⟩,
      fun x hx => localRoom.real x hx.1⟩,
    ?_, ?_⟩
  · have identifying : 7 ≤ J := by dsimp [J]; omega
    obtain ⟨jets, serve⟩ := bounds.of_order_le identifying
    exact ⟨jets, fun A hj ht tuned O box compact held range slow =>
      serve A hj ht tuned O box compact (held.trans inter_subset_left) range slow⟩
  · intro basePower baseGt baseLe Q hj ht below
    obtain ⟨angle, gaps⟩ := classes Q ht below
    let j : Fin (jetOrder + 1) := ⟨Q.jetOrder, Nat.lt_succ_of_le hj⟩
    have order : max Q.jetOrder jetsG + max Q.taylorOrder jetsG + max 24 Q.taylorOrder + 7 + 1 =
        requestOrder j + 1 := by rw [ht]
    let slow : WindowBackgroundsIn Z nearP
        (max Q.jetOrder jetsG + max Q.taylorOrder jetsG + max 24 Q.taylorOrder + 7 + 1) :=
      order.symm ▸ backgroundsAt j
    have jet_eq {s t : ℕ} (same : s = t) (slow₁ : WindowBackgroundsIn Z nearP s)
        (slow₂ : WindowBackgroundsIn Z nearP t) : slow₁.jets = slow₂.jets := by
      cases same
      rfl
    have service := G.roomChart_windowServesWithPreparedCut S.contextData.regime weight0 σ slot bgCover logCover
      baseGt baseLe Q lead0 reserve0 (fun j => ⟨join0 j, angle j⟩) gaps ρ0 roomInside slow
    have rateOrder : max Q.jetOrder jetsG + max Q.taylorOrder jetsG + max 24 Q.taylorOrder + 7 =
        requestOrder j := Nat.add_right_cancel order
    rw [jet_eq order slow (backgroundsAt j), rateOrder] at service
    exact service.restrict_room_raise_jets subset_rfl (Finset.le_sup (f := jetsAt) (Finset.mem_univ j))

/-- The fixed Taylor order and bound on jet order determine an ordinary room
and angle ceiling for the selected solved slot. The finitely many jet
orders give one trial order before the numerical controls. -/
theorem roomChart_windowServesAtOrders_atUniformJets (G : SheetGraph X L weight)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (jetOrder taylorOrder : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ), (∀ j, 0 < cap j) ∧ RealNeighbourhood Z near ∧
      WindowBackgroundsIn Z near 7 ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder = taylorOrder →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth Z) jets Q := by
  obtain ⟨cap, near, jets, positive, room, backgrounds, serve⟩ :=
    G.roomChart_windowServesAtOrders_atUniformJets_forPowers σ slot bgCover logCover weight0 frame native
      old jetOrder taylorOrder
  exact ⟨cap, near, jets, positive, room, backgrounds, serve basePower baseGt baseLe⟩

/-- The fixed Taylor order and bound on jet order determine an ordinary room
and angle ceiling for the selected solved slot. Each request below the
ceiling then has its own marked window service in this room. -/
theorem roomChart_windowServesAtOrders (G : SheetGraph X L weight)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (jetOrder taylorOrder : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)), (∀ j, 0 < cap j) ∧ RealNeighbourhood Z near ∧
      WindowBackgroundsIn Z near 7 ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder = taylorOrder →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) → ∃ jets : ℕ,
          WindowServesRoomsWith Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth Z) jets Q := by
  obtain ⟨cap, near, jets, positive, room, backgrounds, serve⟩ :=
    G.roomChart_windowServesAtOrders_atUniformJets σ slot bgCover logCover baseGt baseLe weight0 frame native
      old jetOrder taylorOrder
  exact ⟨cap, near, positive, room, backgrounds, fun Q hj ht below => ⟨jets, serve Q hj ht below⟩⟩

/-- At a fixed side power the reference jet order is uniform over the allowed requests. -/
theorem roomChart_windowServesAtOrders_withUniformJets (G : SheetGraph X L weight)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (jetOrder taylorOrder : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ), (∀ j, 0 < cap j) ∧ RealNeighbourhood Z near ∧
      WindowBackgroundsIn Z near 7 ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder = taylorOrder →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth Z) jets Q := by
  exact G.roomChart_windowServesAtOrders_atUniformJets σ slot bgCover logCover baseGt baseLe weight0
    frame native old jetOrder taylorOrder

#print axioms roomChart_windowServesAtOrders_withUniformJets
#print axioms roomChart_windowServesAtOrders_atUniformJets_forPowers
#print axioms roomChart_windowServesAtOrders_atUniformJets
#print axioms WindowBackgroundsIn.of_order_le
#print axioms roomChart_windowServesAtOrders

end SheetGraph

end Hilbert16.CleanRoom
