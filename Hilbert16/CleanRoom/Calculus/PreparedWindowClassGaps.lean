import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchWindowJets
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowGaps
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSolvedGaps
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Prepared gaps on the working class of a solved chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- Combine the sheets on the actual shorter reading with the vertical jets
on the class of its old chart. The maximum lead and reserve are fixed before
forming either request at the actual backstep.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,795–869,927–1004`. -/
theorem preparedRoomWindowGapsForClass_of_sheets (σ : G.SheetRoom) (base : PacketRequest m n k b)
    (keep K : ℕ) (two : 2 ≤ K) {broad N : ℕ} (hbroad : broad = G.order + 3)
    (hN : N = higherOrder keep K + 3 + broad + G.centre.broad + K + 1)
    {V₁ V₂ : Set (Space n)} {join : Fin m → ℝ} {jets₁ jets₂ : ℕ} {ρ lead₁ lead₂ reserve : ℝ}
    (lead₁0 : 0 ≤ lead₁) (nonnegative : 0 ≤ reserve)
    (branchJets : ∀ Q : PacketRequest m (n + q) k (Fin.append b u), (roomOldRequest base).SameBeforeCeiling Q →
      (∀ j, Q.maximumJoinEpsilon j ≤ (roomOldRequest (q := q) (u := u) base).maximumJoinEpsilon j) →
      ∃ side : ℝ, BranchWindowJetsIn X G.room G.wide G.old G.power Q keep K V₂ side jets₂ lead₂)
    (sheets : let lead := max lead₁ lead₂
      ∀ actual : PacketRequest m n k b, base.SameBeforeCeiling actual →
        (∀ j, actual.maximumJoinEpsilon j ≤ base.maximumJoinEpsilon j) → ∃ side : ℝ,
        G.PreparedRoomWindowSheetsAtCut σ
          ((roomOldRequest actual).withBackstep (actual.backstep + (lead + reserve + 1) + 2)
            (roomOldRequest_backstep_le actual (by dsimp [lead]; linarith [le_max_left lead₁ lead₂])))
          N broad (actual.backstep + lead + 2) V₁ side join jets₁ ρ lead₁ reserve nonnegative) :
    let lead := max lead₁ lead₂
    ∀ actual : PacketRequest m n k b, base.SameBeforeCeiling actual →
      (∀ j, actual.maximumJoinEpsilon j ≤ base.maximumJoinEpsilon j) → ∃ side : ℝ,
      G.PreparedRoomWindowGapsAtCut σ
        ((roomOldRequest actual).withBackstep (actual.backstep + (lead + reserve + 1) + 2)
          (roomOldRequest_backstep_le actual (by dsimp [lead]; linarith [le_max_left lead₁ lead₂])))
        keep K (actual.backstep + lead + 2) (V₁ ∩ V₂) side join (max (max jets₁ jets₂) N) lead reserve nonnegative := by
  dsimp only
  intro actual same capped
  let β := max lead₁ lead₂
  let Q : PacketRequest m (n + q) k (Fin.append b u) :=
    (roomOldRequest actual).withBackstep (actual.backstep + (β + reserve + 1) + 2)
      (roomOldRequest_backstep_le actual (by dsimp [β]; linarith [le_max_left lead₁ lead₂]))
  have taylor : max 24 actual.taylorOrder = max 24 base.taylorOrder := by rw [same.taylorOrder]
  have oldClass : (roomOldRequest (q := q) (u := u) base).SameBeforeCeiling (roomOldRequest actual) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, taylor, rfl, rfl, rfl, rfl, rfl⟩
  have sameOld : (roomOldRequest (q := q) (u := u) base).SameBeforeCeiling Q :=
    oldClass.trans (sameBeforeCeiling_withBackstep _ _ _)
  have oldCaps (j : Fin m) : Q.maximumJoinEpsilon j ≤ (roomOldRequest (q := q) (u := u) base).maximumJoinEpsilon j := by
    change 16 * actual.maximumJoinEpsilon j ≤ 16 * base.maximumJoinEpsilon j
    exact mul_le_mul_of_nonneg_left (capped j) (by norm_num)
  obtain ⟨side₁, sheet⟩ := sheets actual same capped
  obtain ⟨side₂, vertical⟩ := branchJets Q sameOld oldCaps
  exact ⟨max side₁ side₂, G.preparedRoomWindowGapsAtCut_of_sheets σ Q keep K two hbroad hN sheet vertical⟩

#print axioms preparedRoomWindowGapsForClass_of_sheets

end SheetGraph

end Hilbert16.CleanRoom
