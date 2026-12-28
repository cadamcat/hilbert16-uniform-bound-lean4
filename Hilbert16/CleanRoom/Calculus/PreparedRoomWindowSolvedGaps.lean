import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchWindowJets
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedReadingRules
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowGaps
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SelectedRoomWindowReads
import Hilbert16.CleanRoom.Calculus.SelectedRoomWindowSolvedJets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The solved gaps of the sheets on the prepared reading family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The root and equation reads supply the sheets on the selected reading
family with its own earlier prepared reference. The side, angles, orders,
neighbourhood and lead precede that choice of family.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,795–939`. -/
def PreparedRoomWindowSheetsAtCut (σ : G.SheetRoom)
    (Qold : PacketRequest m (n + q) k (Fin.append b u)) (N broad : ℕ)
    (cut : ℝ) (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ)
    (ρ lead reserve : ℝ) (nonnegative : 0 ≤ reserve) : Prop :=
  ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (P : PreparedBeforeData A reserve nonnegative),
    side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
    (∀ j, 4 * R.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) → jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
    R.backstep = cut → R.backstep + reserve < Qold.backstep → G.RoomFamily σ A →
    P.reference.InAngularRooms →
    (∀ i, (P.reference.test i).geometry.sidePower = (A.test i).geometry.sidePower) →
    (∀ i sign (j : Fin m), j.val + 1 = m →
      ((A.test i).geometry.room sign j).fringe ⊆ ((P.reference.test i).geometry.room sign j).fringe) →
    RoomBox σ R V →
    ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
      RoomFamilySheets S σ.realDomain W.chart G.room G.wide G.centre G.old G.tag V A
        weight G.sidePower N broad N ρ broadRadius C p lead

/-- Compose the selected sheets at the working cut with the vertical jet
read and the gap estimate on precisely the same family.
Source: `04-calculus.tex:46–77,795–869,927–1004`. -/
theorem preparedRoomWindowGapsAtCut_of_sheets (σ : G.SheetRoom)
    (Qold : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ) (two : 2 ≤ K)
    {broad N : ℕ} (hbroad : broad = G.order + 3)
    (hN : N = higherOrder keep K + 3 + broad + G.centre.broad + K + 1)
    {cut : ℝ} {V₁ V₂ : Set (Space n)} {side₁ side₂ : ℝ} {join : Fin m → ℝ} {jets₁ jets₂ : ℕ}
    {ρ lead₁ lead₂ reserve : ℝ} {nonnegative : 0 ≤ reserve}
    (sheets : G.PreparedRoomWindowSheetsAtCut σ Qold N broad cut V₁ side₁ join jets₁ ρ lead₁ reserve nonnegative)
    (branchJets : BranchWindowJetsIn X G.room G.wide G.old G.power Qold keep K V₂ side₂ jets₂ lead₂) :
    G.PreparedRoomWindowGapsAtCut σ Qold keep K cut (V₁ ∩ V₂) (max side₁ side₂) join
      (max (max jets₁ jets₂) N) (max lead₁ lead₂) reserve nonnegative := by
  intro R ι A P sideQ joinQ joinOld jetQ taylorQ back short fam angular powers fringe fit
  have orders {x : ℕ} (h : max (max jets₁ jets₂) N ≤ x) : jets₁ ≤ x ∧ jets₂ ≤ x ∧ N ≤ x :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans h, ((le_max_right _ _).trans (le_max_left _ _)).trans h,
      (le_max_right _ _).trans h⟩
  have fit₁ : RoomBox σ R V₁ := fun x hx => ⟨(fit x hx).1.1, (fit x hx).2⟩
  obtain ⟨_, _, _, _, C0, _, served⟩ := sheets A P ((le_max_left _ _).trans sideQ) joinQ joinOld
    (orders jetQ).1 (orders taylorQ).1 back short fam angular powers fringe fit₁
  obtain ⟨explicit, floor⟩ := P.readingRules
  have jets := G.roomWindowJetRead_of_sheets σ Qold keep K hbroad hN branchJets A
    ((le_max_right _ _).trans sideQ) joinOld (orders jetQ).2.1 (orders taylorQ).2.1
    (orders jetQ).2.2 (orders taylorQ).2.2 ((le_add_of_nonneg_right nonnegative).trans_lt short)
    fam explicit floor fit C0 served
  exact WindowJetRead.gaps G two jets

#print axioms preparedRoomWindowGapsAtCut_of_sheets

end SheetGraph

end Hilbert16.CleanRoom
