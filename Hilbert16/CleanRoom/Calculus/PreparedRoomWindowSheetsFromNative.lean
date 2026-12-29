import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.FixedWindowEquationBranchReads
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSolvedGaps
import Hilbert16.CleanRoom.Calculus.FixedWindowRoomSheets
/-! # The short solved-room sheets from the selected native schedules
Source: `03-separation.tex:91–147,191–205`; `04-calculus.tex:46–77,795–939`.
-/

noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The root and equation reads supply the sheets on the selected reading
family with its own earlier prepared reference. The side, angles, orders,
neighbourhood and lead precede that choice of family.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,795–939`. -/
def PreparedRoomWindowSheetsAtCutWithReference (G : SheetGraph X L weight) (σ : G.SheetRoom)
    (Qold : PacketRequest m (n + q) k (Fin.append b u)) (N broad : ℕ)
    (cut : ℝ) (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ)
    (ρ lead reserve : ℝ) (nonnegative : 0 ≤ reserve) : Prop :=
  ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (prepared : PreparedSheetReference A reserve nonnegative),
    side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
    (∀ j, 4 * R.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) → jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
    R.backstep = cut → R.backstep ≤ Qold.backstep → G.RoomFamily σ A →
    RoomBox σ R V →
    ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
      RoomFamilySheets S σ.realDomain W.chart G.room G.wide G.centre G.old G.tag V A
        weight G.sidePower N broad N ρ broadRadius C p lead

/-- At the two finite word sets of the solved reader, choose the room,
jet budget, radius and reserve before the old request. Its angle budget
then serves the native short reading at the prescribed cut. -/
theorem exists_preparedRoomWindowSheetsAtCut_of_nativeFrameClasses_atRadius (G : SheetGraph X L weight)
    (σ : G.SheetRoom) {broad N : ℕ} (low : G.order + 3 ≤ broad) (mid : broad < N) (deep : G.centre.broad < N)
    {ρ : ℝ} (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words) :
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (reserve : ℝ) (nonnegative : 0 ≤ reserve),
      ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
        ∀ (Qold : PacketRequest m (n + q) k (Fin.append b u)),
          (∀ j, Qold.maximumJoinEpsilon j ≤ cap j) → ∀ cut : ℝ, ∃ side : ℝ,
            G.PreparedRoomWindowSheetsAtCut σ Qold N broad cut V side cap jets ρ 0 reserve nonnegative := by
  have roots : PreparedWindowBranchRoomSchedule X G.room G.wide G.old G.order G.power
      weight G.sidePower G.outer N Finset.univ :=
    exists_preparedWindowBranchReads_of_nativeFrameClasses X S.contextData.regime G.room G.wide le_rfl G.sharp
      weight0 G.outer_side G.side_top (G.outer_large.trans G.outer_side).le N frame (native N)
  have reads : PreparedWindowBranchRoomSchedule X G.room G.wide G.old G.order G.power
      0 4 3 (N + 1) Finset.univ :=
    exists_preparedWindowBranchReads_of_nativeFrameClasses X S.contextData.regime G.room G.wide le_rfl G.sharp
      (by norm_num) (by norm_num) le_rfl (by norm_num) (N + 1) frame (native (N + 1))
  have N1 : 1 ≤ N := by omega
  obtain ⟨cap, cap0, reserve, reserve0, V, jets, opened, germ, serve⟩ :=
    exists_preparedWindowRoomSheetPlanForClasses_atRadius X S.contextData.regime G.room G.wide G.scheme G.exponent G.fine
      G.centred low mid deep N1 G.outer_power ρ0 seams Finset.univ roots reads σ.realDomain σ.tagged
  refine ⟨cap, cap0, reserve, reserve0, V, jets, opened, germ, fun Qold capped cut => ?_⟩
  let ceiling (j : Fin m) := Qold.maximumJoinEpsilon j / 4
  have positive (j : Fin m) : 0 < ceiling j := div_pos (Qold.maximumJoinEpsilon_positive j) four_pos
  have small (j : Fin m) : 4 * ceiling j ≤ cap j := by
    dsimp [ceiling]
    linarith [capped j]
  obtain ⟨side, joins, joins0, sheets⟩ := serve cut positive small
  refine ⟨side, fun {R ι} A prepared sideFits _ angles jet taylor atCut _ fam _ _ terminal _ => ?_⟩
  have fits (j : Fin m) : R.maximumJoinEpsilon j ≤ joins j := by
    have le : R.maximumJoinEpsilon j ≤ ceiling j := by
      dsimp [ceiling]
      linarith [angles j]
    exact le.trans ((joins0 j).2 (Finset.mem_univ j))
  exact sheets A prepared atCut.le sideFits fits jet taylor fam.tuned fam.taylor fam.powers
    (prepared.retainsFringe_of_terminal terminal)

/-- The terminal seam radius can be selected with the limiting square. -/
theorem exists_preparedRoomWindowSheetsAtCut_of_nativeFrameClasses (G : SheetGraph X L weight)
    (σ : G.SheetRoom) {broad N : ℕ} (low : G.order + 3 ≤ broad) (mid : broad < N) (deep : G.centre.broad < N)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words) :
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (reserve : ℝ) (nonnegative : 0 ≤ reserve),
      ∃ (V : Set (Space n)) (jets : ℕ) (ρ : ℝ), IsOpen V ∧ b ∈ V ∧ 0 < ρ ∧
        ∀ (Qold : PacketRequest m (n + q) k (Fin.append b u)),
          (∀ j, Qold.maximumJoinEpsilon j ≤ cap j) → ∀ cut : ℝ, ∃ side : ℝ,
            G.PreparedRoomWindowSheetsAtCut σ Qold N broad cut V side cap jets ρ 0 reserve nonnegative := by
  obtain ⟨ρ, ρ0, seams⟩ := exists_limitSeam_uniform P
  obtain ⟨cap, cap0, reserve, reserve0, V, jets, opened, germ, read⟩ :=
    G.exists_preparedRoomWindowSheetsAtCut_of_nativeFrameClasses_atRadius σ low mid deep ρ0 seams weight0 frame native
  exact ⟨cap, cap0, reserve, reserve0, V, jets, ρ, opened, germ, ρ0, read⟩

end Hilbert16.CleanRoom.SheetGraph
