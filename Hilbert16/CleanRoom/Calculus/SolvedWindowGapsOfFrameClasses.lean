import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchWindowJets
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowGaps
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSheetsFromNative
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSolvedGaps
import Hilbert16.CleanRoom.Calculus.PreparedWindowClassGaps
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedVerticalFrameClass
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The short sheet and vertical gap reads on the selected old frame classes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The selected finite old frame classes serve both the short sheets and
vertical jets over the same provisional cut of the solved request.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,795–869,927–1004`. -/
theorem exists_preparedRoomWindowGaps_of_nativeFrameClasses (G : SheetGraph X L weight)
    (σ : G.SheetRoom) (T : ℕ) (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words) :
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (reserve : ℝ) (reserve0 : 0 ≤ reserve),
      ∃ (V : Set (Space n)) (join : Fin m → ℝ) (jets : ℕ) (lead : ℝ) (lead0 : 0 ≤ lead),
        IsOpen V ∧ b ∈ V ∧ (∀ j, 0 < join j) ∧
        ∀ base : PacketRequest m n k b, base.taylorOrder = T → (∀ j, base.maximumJoinEpsilon j ≤ cap j) →
          (∀ j, 4 * base.maximumJoinEpsilon j ≤ join j) ∧
          ∀ actual : PacketRequest m n k b, base.SameBeforeCeiling actual →
            (∀ j, actual.maximumJoinEpsilon j ≤ base.maximumJoinEpsilon j) → ∃ side : ℝ,
            G.PreparedRoomWindowGapsAtCut σ
              ((roomOldRequest actual).withBackstep (actual.backstep + (lead + reserve + 1) + 2)
                (roomOldRequest_backstep_le actual (by linarith)))
              (max G.order (max 24 actual.taylorOrder)) (max 24 actual.taylorOrder)
              (actual.backstep + lead + 2) V side join jets lead reserve reserve0 := by
  let K := max 24 T
  let keep := max G.order K
  let broad := G.order + 3
  let N := higherOrder keep K + 3 + broad + G.centre.broad + K + 1
  obtain ⟨sheetCap, sheetCap0, reserve, reserve0, V₁, jets₁, ρ, open₁, germ₁, _, sheets⟩ :=
    G.exists_preparedRoomWindowSheetsAtCut_of_nativeFrameClasses σ (broad := broad) (N := N)
      le_rfl (by dsimp [N]; omega) (by dsimp [N]; omega) weight0 frame native
  obtain ⟨verticalCap, verticalCap0, V₂, jets₂, verticalLead, open₂, germ₂, _, vertical⟩ :=
    exists_roomBranchWindowJets_of_nativeFrameClasses X S.contextData.regime G.room G.wide frame
      T keep K (le_max_right _ _) (le_max_left _ _) (Nat.le_succ _)
  let cap (j : Fin m) := min (sheetCap j / 16) (verticalCap j / 16)
  let lead := max 0 verticalLead
  have lead0 : 0 ≤ lead := le_max_left _ _
  refine ⟨cap, fun j => lt_min (div_pos (sheetCap0 j) (by norm_num)) (div_pos (verticalCap0 j) (by norm_num)),
    reserve, reserve0, V₁ ∩ V₂, sheetCap, max (max jets₁ jets₂) N, lead, lead0, open₁.inter open₂,
    ⟨germ₁, germ₂⟩, sheetCap0, fun base order capped => ?_⟩
  have capSheet (j : Fin m) : 16 * base.maximumJoinEpsilon j ≤ sheetCap j := by
    have bound := (capped j).trans (min_le_left (sheetCap j / 16) (verticalCap j / 16))
    linarith
  have capVertical (j : Fin m) : 16 * base.maximumJoinEpsilon j ≤ verticalCap j := by
    have bound := (capped j).trans (min_le_right (sheetCap j / 16) (verticalCap j / 16))
    linarith
  refine ⟨fun j => by linarith [base.maximumJoinEpsilon_positive j, capSheet j], ?_⟩
  have two : 2 ≤ K := by dsimp [K]; omega
  have gaps := G.preparedRoomWindowGapsForClass_of_sheets σ base keep K two rfl rfl
    (lead₁ := 0) (lead₂ := verticalLead) (jets₁ := jets₁) (ρ := ρ) (join := sheetCap)
    le_rfl reserve0 (fun Q same caps => vertical base order Q same (fun j => (caps j).trans (capVertical j))) (by
      dsimp only
      intro actual _ actualCaps
      let Q := (roomOldRequest (q := q) (u := u) actual).withBackstep (actual.backstep + (lead + reserve + 1) + 2)
        (roomOldRequest_backstep_le actual (by linarith))
      have cappedQ (j : Fin m) : Q.maximumJoinEpsilon j ≤ sheetCap j := by
        change 16 * actual.maximumJoinEpsilon j ≤ sheetCap j
        exact (mul_le_mul_of_nonneg_left (actualCaps j) (by norm_num)).trans (capSheet j)
      exact sheets Q cappedQ (actual.backstep + lead + 2))
  intro actual same actualCaps
  have orderActual : actual.taylorOrder = T := same.taylorOrder.trans order
  simpa only [keep, K, orderActual] using gaps actual same actualCaps

#print axioms exists_preparedRoomWindowGaps_of_nativeFrameClasses

end Hilbert16.CleanRoom.SheetGraph
