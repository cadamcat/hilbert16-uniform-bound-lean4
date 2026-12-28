import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchWindowJets
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowGaps
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSolvedGaps
import Hilbert16.CleanRoom.Calculus.PreparedWindowClassGaps
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.ScheduledCommonPoints
import Hilbert16.CleanRoom.Calculus.ScheduledCommonVertical
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedWindowGapsOfFrameClasses
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The angular reserve for the solved gaps

Use the intersection of the common sheet room and the vertical
comparison room. The old requests multiply the angles by sixteen,
so the corresponding fraction of the two ceilings works at every
Taylor order.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,795–869,927–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

def CommonSheets (G : SheetGraph X L weight) (σ : G.SheetRoom) : Prop :=
  ∃ (cap : Fin m → ℝ) (U : Set (Space n)), (∀ j, 0 < cap j) ∧ IsOpen U ∧ b ∈ U ∧
    ∀ N : ℕ, G.order + 3 < N → G.centre.broad < N →
      ∃ (reserve : ℝ) (nonnegative : 0 ≤ reserve) (jets : ℕ) (ρ : ℝ), 0 < ρ ∧
        ∀ Q : PacketRequest m (n + q) k (Fin.append b u),
          (∀ j, Q.maximumJoinEpsilon j ≤ cap j) → ∀ cut : ℝ, ∃ side : ℝ,
            G.PreparedRoomWindowSheetsAtCut σ Q N (G.order + 3) cut U side cap jets ρ 0 reserve nonnegative

def CommonGaps (G : SheetGraph X L weight) (σ : G.SheetRoom) : Prop :=
  ∃ (cap : Fin m → ℝ) (U : Set (Space n)), (∀ j, 0 < cap j) ∧ IsOpen U ∧ b ∈ U ∧
    ∀ T : ℕ, ∃ (reserve : ℝ) (reserve0 : 0 ≤ reserve)
      (join : Fin m → ℝ) (jets : ℕ) (lead : ℝ) (lead0 : 0 ≤ lead),
        (∀ j, 0 < join j) ∧
        ∀ base : PacketRequest m n k b, base.taylorOrder = T → (∀ j, base.maximumJoinEpsilon j ≤ cap j) →
          (∀ j, 4 * base.maximumJoinEpsilon j ≤ join j) ∧
          ∀ actual : PacketRequest m n k b, base.SameBeforeCeiling actual →
            (∀ j, actual.maximumJoinEpsilon j ≤ base.maximumJoinEpsilon j) → ∃ side : ℝ,
            G.PreparedRoomWindowGapsAtCut σ
              ((roomOldRequest actual).withBackstep (actual.backstep + (lead + reserve + 1) + 2)
                (roomOldRequest_backstep_le actual (by linarith)))
              (max G.order (max 24 actual.taylorOrder)) (max 24 actual.taylorOrder)
              (actual.backstep + lead + 2) U side join jets lead reserve reserve0

theorem commonGaps {V : ServedChart S.context} {Y : WideSquare S V.toWideChart}
    (G : SheetGraph Y L weight) (σ : G.SheetRoom) {near : Set (ComplexSpace (n + q))}
    (fixed : CommonFrameRooms V near) (points : Y.square.CommonPointReads)
    (marks : G.old = V.mark) (power : G.power = V.power) (order : V.order ≤ G.order)
    (plan : G.CommonSheets σ) : G.CommonGaps σ := by
  obtain ⟨sheetCap, U₁, sheetCap0, open₁, germ₁, atN⟩ := plan
  obtain ⟨verticalCap, U₂, verticalCap0, open₂, germ₂, atT⟩ := Y.commonVertical fixed points G.room G.wide
  let cap (j : Fin m) := min (sheetCap j / 16) (verticalCap j / 16)
  refine ⟨cap, U₁ ∩ U₂, fun j => lt_min (div_pos (sheetCap0 j) (by norm_num))
    (div_pos (verticalCap0 j) (by norm_num)), open₁.inter open₂, ⟨germ₁, germ₂⟩, fun T => ?_⟩
  let K := max 24 T
  let keep := max G.order K
  let broad := G.order + 3
  let N := higherOrder keep K + 3 + broad + G.centre.broad + K + 1
  obtain ⟨reserve, reserve0, jets₁, ρ, _, sheets⟩ :=
    atN N (by dsimp [N, broad]; omega) (by dsimp [N]; omega)
  obtain ⟨jets₂, verticalLead, _, vertical⟩ :=
    atT T keep K (le_max_right _ _) (order.trans (le_max_left _ _))
  let lead := max 0 verticalLead
  have lead0 : 0 ≤ lead := le_max_left _ _
  refine ⟨reserve, reserve0, sheetCap, max (max jets₁ jets₂) N, lead, lead0, sheetCap0, fun base eq capped => ?_⟩
  have capSheet (j : Fin m) : 16 * base.maximumJoinEpsilon j ≤ sheetCap j := by
    have bound := (capped j).trans (min_le_left (sheetCap j / 16) (verticalCap j / 16))
    linarith
  have capVertical (j : Fin m) : 16 * base.maximumJoinEpsilon j ≤ verticalCap j := by
    have bound := (capped j).trans (min_le_right (sheetCap j / 16) (verticalCap j / 16))
    linarith
  refine ⟨fun j => by linarith [base.maximumJoinEpsilon_positive j, capSheet j], ?_⟩
  have two : 2 ≤ K := by dsimp [K]; omega
  have gaps := G.preparedRoomWindowGapsForClass_of_sheets σ base keep K two rfl rfl
    (lead₁ := 0) (lead₂ := verticalLead) (jets₁ := jets₁) (jets₂ := jets₂) (ρ := ρ) (join := sheetCap)
    (V₁ := U₁) (V₂ := U₂) le_rfl reserve0 (by
      intro Q same caps
      rw [marks, power]
      exact vertical base eq Q same (fun j => (caps j).trans (capVertical j))) (by
      dsimp only
      intro actual _ actualCaps
      let Q := (roomOldRequest (q := q) (u := u) actual).withBackstep (actual.backstep + (lead + reserve + 1) + 2)
        (roomOldRequest_backstep_le actual (by linarith))
      have cappedQ (j : Fin m) : Q.maximumJoinEpsilon j ≤ sheetCap j := by
        change 16 * actual.maximumJoinEpsilon j ≤ sheetCap j
        exact (mul_le_mul_of_nonneg_left (actualCaps j) (by norm_num)).trans (capSheet j)
      exact sheets Q cappedQ (actual.backstep + lead + 2))
  intro actual same actualCaps
  have orderActual : actual.taylorOrder = T := same.taylorOrder.trans eq
  simpa only [keep, K, orderActual] using gaps actual same actualCaps

#print axioms commonGaps

end Hilbert16.CleanRoom.SheetGraph
