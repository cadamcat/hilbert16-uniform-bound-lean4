import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FixedWindowEquationBranchReads
import Hilbert16.CleanRoom.Calculus.FixedWindowRoomSheets
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PreparedMemberCarrier
import Hilbert16.CleanRoom.Calculus.PreparedMemberNativeSheets
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSheetsFromNative
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SolvedTerminalSeamMargin
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSlotSlow
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The finite room of a native member calculation

The old swept and angular readers use one ordinary patch. The wide
branch and the native roots can be read in a common room there at any
fixed finite sheet order.
Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:46–77,663–694,795–869,1060–1086`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

/-- A common neighbourhood for the sweep curves and the fixed ordinary
box determines a trial radius before numerical controls are chosen.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:42–77,101–127`.
-/
theorem exists_nativePreparedMemberTrialRoom_in (W : OrdinaryRoom (n + q) (Fin.append b u))
    {near sweepNear : Set (ComplexSpace (n + q))}
    (opened : IsOpen near) (contains : Blueprint.complexify (Fin.append b u) ∈ near)
    (sweepOpen : IsOpen sweepNear) (sweepGerm : Blueprint.complexify (Fin.append b u) ∈ sweepNear)
    {ρ cleanupRadius : ℝ} (ρ0 : 0 < ρ) (cleanup0 : 0 < cleanupRadius) :
    ∃ (room : Set (ComplexSpace (n + q))) (radius : ℝ), IsOpen room ∧ 0 < radius ∧
      ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room ∧
      room ⊆ ((near ∩ W.larger) ∩ sweepNear) ∩
        {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} ∧
      radius ≤ ρ ∧ radius ≤ cleanupRadius := by
  let real : ComplexSpace (n + q) → Space (n + q) := fun z i => (z i).re
  have continuous : Continuous real := continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
  let room := ((near ∩ W.larger) ∩ sweepNear) ∩ real ⁻¹' V.chart.ordinaryDomain
  have openRoom : IsOpen room :=
    ((opened.inter W.larger_open).inter sweepOpen).inter (V.chart.ordinaryDomain_open.preimage continuous)
  have realGerm : real (Blueprint.complexify (Fin.append b u)) ∈ V.chart.ordinaryDomain := by
    simpa [real, Blueprint.complexify] using V.chart.ordinary_contains
  have germ : Blueprint.complexify (Fin.append b u) ∈ room :=
    ⟨⟨⟨contains, W.closure_inside (subset_closure W.contains_germ)⟩, sweepGerm⟩, realGerm⟩
  obtain ⟨r, r0, inside⟩ := Metric.isOpen_iff.mp openRoom _ germ
  let radius := min r (min ρ cleanupRadius)
  exact ⟨room, radius, openRoom, lt_min r0 (lt_min ρ0 cleanup0), (ball_subset_ball (min_le_left _ _)).trans inside,
    subset_rfl, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

/-- The selected frame room, the old ordinary box and the old sweep
neighbourhood contain a common ball. The limiting scale and the
cleanup schedule may impose a smaller radius. -/
theorem exists_nativePreparedMemberTrialRoom (law : ListAnswers (V.restrict frameCut) old g) (a : law.Answer)
    {near : Set (ComplexSpace (n + q))} (opened : IsOpen near) (contains : Blueprint.complexify (Fin.append b u) ∈ near)
    {ρ cleanupRadius : ℝ} (ρ0 : 0 < ρ) (cleanup0 : 0 < cleanupRadius) :
    ∃ (room : Set (ComplexSpace (n + q))) (radius : ℝ), IsOpen room ∧ 0 < radius ∧
      ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room ∧
      room ⊆ ((near ∩ (law.working a).controls.ordinary.larger) ∩ (law.good a).sweeps.near) ∩
        {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} ∧
      radius ≤ ρ ∧ radius ≤ cleanupRadius :=
  exists_nativePreparedMemberTrialRoom_in (V := V) (law.working a).controls.ordinary opened contains
    (law.good a).sweeps.near_open (law.good a).sweeps.near_mem ρ0 cleanup0

/-- All selected old answers with the same ordinary box and a shared
sweep neighbourhood use the same trial room and radius. -/
theorem exists_nativePreparedMemberTrialRoom_of_class (law : ListAnswers (V.restrict frameCut) old g)
    (template : PacketRequest m (n + q) k (Fin.append b u))
    {near sweepNear : Set (ComplexSpace (n + q))}
    (opened : IsOpen near) (contains : Blueprint.complexify (Fin.append b u) ∈ near)
    (sweepOpen : IsOpen sweepNear) (sweepGerm : Blueprint.complexify (Fin.append b u) ∈ sweepNear)
    {ρ cleanupRadius : ℝ} (ρ0 : 0 < ρ) (cleanup0 : 0 < cleanupRadius) :
    ∃ (room : Set (ComplexSpace (n + q))) (radius : ℝ), IsOpen room ∧ 0 < radius ∧
      ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room ∧
      radius ≤ ρ ∧ radius ≤ cleanupRadius ∧
      ∀ a : law.Answer, template.SameBeforeCeiling (law.working a).controls →
        sweepNear ⊆ (law.good a).sweeps.near →
        room ⊆ ((near ∩ (law.working a).controls.ordinary.larger) ∩ (law.good a).sweeps.near) ∩
          {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} := by
  obtain ⟨room, radius, roomOpen, radius0, fit, inside, root, cleanup⟩ :=
    exists_nativePreparedMemberTrialRoom_in (V := V) template.ordinary opened contains sweepOpen sweepGerm ρ0 cleanup0
  refine ⟨room, radius, roomOpen, radius0, fit, root, cleanup, fun a same sweep => ?_⟩
  rw [same.ordinary]
  exact inside.trans fun _ h => ⟨⟨h.1.1, sweep h.1.2⟩, h.2⟩

/-- The actual old request fixes one side bound for every shorter
reading cut. Its backstep bounds all such cuts in the proof of the
recorded root calculation.
Source: `04-calculus.tex:42–77,795–869`.
-/
theorem exists_nativePreparedMemberRootRoom_uniformSide (Gx : SheetGraph X L weight)
    (one : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    {J broad : ℕ} (low : Gx.order + 3 ≤ broad) (mid : broad < J + 3) (deep : Gx.centre.broad < J + 3)
    {ρ : ℝ} (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ)
    (weight0 : 0 ≤ weight) {depth : RayDepth V.chart}
    (frame : NativeWindowFrameClasses V.toWideChart Gx.old Gx.order Gx.power depth)
    (native : ∀ words, NativeWindowEquationSelections S V.toWideChart Gx.old Gx.power words) :
    ∃ (cap : Fin m → ℝ) (reserve : ℝ) (reserve0 : 0 ≤ reserve)
      (rootsRoom U : Set (Space n)) (rootJets branchJets : ℕ),
      (∀ j, 0 < cap j) ∧ IsOpen U ∧ b ∈ U ∧ U ⊆ rootsRoom ∧
      X.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U branchJets ρ ∧
      ∀ (W : PacketRequest m (n + q) k (Fin.append b u)), (∀ j, W.maximumJoinEpsilon j ≤ cap j) →
        ∃ side : ℝ, ∀ cut : ℝ,
          Gx.PreparedRoomWindowSheetsAtCutWithReference Gx.wideSheetRoom W (J + 3) broad cut rootsRoom side cap rootJets
            ρ 0 reserve reserve0 := by
  have roots : PreparedWindowBranchRoomScheduleUsing X Gx.room Gx.wide Gx.old Gx.order Gx.power
      weight Gx.sidePower Gx.outer (@PreparedSheetReference m n k F b) (J + 3) Finset.univ :=
    exists_preparedWindowBranchReads_of_nativeFrameClasses_withReference X S.contextData.regime Gx.room Gx.wide
      le_rfl Gx.sharp weight0 Gx.outer_side Gx.side_top (Gx.outer_large.trans Gx.outer_side).le (J + 3) frame (native (J + 3))
  have reads : PreparedWindowBranchRoomScheduleUsing X Gx.room Gx.wide Gx.old Gx.order Gx.power
      0 4 3 (@PreparedSheetReference m n k F b) (J + 4) Finset.univ :=
    exists_preparedWindowBranchReads_of_nativeFrameClasses_withReference X S.contextData.regime Gx.room Gx.wide
      le_rfl Gx.sharp (by norm_num) (by norm_num) le_rfl (by norm_num) (J + 4) frame (native (J + 4))
  obtain ⟨cap, positive, reserve, reserve0, rootRoom, rootJets, openRoot, inRoot, serve⟩ :=
    exists_preparedWindowRoomSheetPlanForClasses_using X S.contextData.regime Gx.room Gx.wide Gx.scheme Gx.exponent
      Gx.fine Gx.centred low mid deep (show 1 ≤ J + 3 by omega) Gx.outer_power ρ0 seams
      (fun {_ _ _ _ _ _} reference smaller enough => reference.smallerReserve smaller enough) Finset.univ roots reads
      Gx.wideSheetRoom.realDomain Gx.wideSheetRoom.tagged
  obtain ⟨U, openU, inU, all⟩ := X.square.roomBranchTestJets one anchors Gx.level_nonneg
    Gx.wideChartCore_free_inside Gx.room Gx.wide ρ0 (J + 2)
  obtain ⟨branchJets, branch⟩ := all (J + 2) le_rfl
  refine ⟨cap, reserve, reserve0, rootRoom, U ∩ rootRoom, rootJets, branchJets, positive, openU.inter openRoot,
    ⟨inU, inRoot⟩, inter_subset_right, ?_, ?_⟩
  · intro R ι A jet taylor tuned
    obtain ⟨K, H, K0, common, read⟩ := branch A jet taylor tuned
    exact ⟨K, H, K0, common, fun i t cut ready inRoom => read i t cut ready inRoom.1⟩
  · intro W capped
    let ceiling (j : Fin m) := W.maximumJoinEpsilon j / 4
    have ceiling0 (j : Fin m) : 0 < ceiling j := div_pos (W.maximumJoinEpsilon_positive j) four_pos
    have small (j : Fin m) : 4 * ceiling j ≤ cap j := by
      dsimp [ceiling]
      linarith [capped j]
    obtain ⟨side, joins, joins0, sheets⟩ := serve W.backstep ceiling0 small
    refine ⟨side, fun cut {R ι} A prepared sideFits _ angles jet taylor _ time family _ => ?_⟩
    have fits (j : Fin m) : R.maximumJoinEpsilon j ≤ joins j := by
      have enough : R.maximumJoinEpsilon j ≤ ceiling j := by
        dsimp [ceiling]
        linarith [angles j]
      exact enough.trans ((joins0 j).2 (Finset.mem_univ j))
    exact sheets A prepared time sideFits fits jet taylor family.tuned family.taylor family.powers

/-- Choose one room for the wide real branch and the recorded root
schedule at the same finite order and terminal radius. -/
theorem exists_nativePreparedMemberRootRoom (Gx : SheetGraph X L weight)
    (one : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    {J broad : ℕ} (low : Gx.order + 3 ≤ broad) (mid : broad < J + 3) (deep : Gx.centre.broad < J + 3)
    {ρ : ℝ} (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ)
    (weight0 : 0 ≤ weight) {depth : RayDepth V.chart}
    (frame : NativeWindowFrameClasses V.toWideChart Gx.old Gx.order Gx.power depth)
    (native : ∀ words, NativeWindowEquationSelections S V.toWideChart Gx.old Gx.power words) :
    ∃ (cap : Fin m → ℝ) (reserve : ℝ) (reserve0 : 0 ≤ reserve)
      (rootsRoom U : Set (Space n)) (rootJets branchJets : ℕ),
      (∀ j, 0 < cap j) ∧ IsOpen U ∧ b ∈ U ∧ U ⊆ rootsRoom ∧
      X.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U branchJets ρ ∧
      ∀ (W : PacketRequest m (n + q) k (Fin.append b u)), (∀ j, W.maximumJoinEpsilon j ≤ cap j) →
        ∀ cut : ℝ, ∃ side : ℝ,
          Gx.PreparedRoomWindowSheetsAtCutWithReference Gx.wideSheetRoom W (J + 3) broad cut rootsRoom side cap rootJets
            ρ 0 reserve reserve0 := by
  obtain ⟨cap, reserve, nonnegative, rootRoom, U, rootJets, branchJets, positive, openU, inU, fits, branch, read⟩ :=
    exists_nativePreparedMemberRootRoom_uniformSide Gx one anchors low mid deep ρ0 seams weight0 frame native
  refine ⟨cap, reserve, nonnegative, rootRoom, U, rootJets, branchJets, positive, openU, inU, fits, branch, ?_⟩
  intro W capped cut
  obtain ⟨side, atCut⟩ := read W capped
  exact ⟨side, atCut cut⟩

#print axioms exists_nativePreparedMemberTrialRoom
#print axioms exists_nativePreparedMemberTrialRoom_of_class
#print axioms exists_nativePreparedMemberRootRoom_uniformSide
#print axioms exists_nativePreparedMemberRootRoom

end Hilbert16.CleanRoom.Series
