import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.BranchPointReads
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FiberTube
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FixedWindowEquationBranchReads
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeNextFringe
import Hilbert16.CleanRoom.Calculus.PreparedRoomSheets
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSheetsFromNative
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSolvedGaps
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.ScheduledCommonGaps
import Hilbert16.CleanRoom.Calculus.ScheduledCommonPoints
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.RequestRooms.AngularRooms
/-! # The sheet comparison with fixed angular and ordinary rooms

The two readings may choose their own orders and reserves. The actual
family has angles below one sixteenth of the two comparison ceilings.
Its longer reference supplies the two shorter ones on the same fringe.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:46–77,795–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Metric Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

def CommonBranchWindows (G : SheetGraph X L weight) (w p outer : ℝ) : Prop :=
  ∃ (cap : Fin m → ℝ) (V : Set (Space n)), (∀ j, 0 < cap j) ∧ IsOpen V ∧ b ∈ V ∧
    ∀ N : ℕ, ∃ (reserve : ℝ) (jets : ℕ), 0 ≤ reserve ∧
      ∀ cut : ℝ, ∃ Q : PacketRequest m (n + q) k (Fin.append b u),
        cut + reserve < Q.backstep ∧ (∀ j, j ∈ Q.retainedJoins ∧ cap j ≤ Q.maximumJoinEpsilon j) ∧
        (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → word ∈ Q.derivatives) ∧
        WindowBranchReadsOnRequestWithReference X G.room G.wide G.old G.order G.power w p outer Q V jets reserve

/-- The sheet room and angle ceiling serve every working order. A
single side bound covers all cuts of the selected old request. -/
def CommonReferencedSheets (G : SheetGraph X L weight) (σ : G.SheetRoom) (ρ : ℝ) : Prop :=
  ∃ (cap : Fin m → ℝ) (U : Set (Space n)), (∀ j, 0 < cap j) ∧ IsOpen U ∧ b ∈ U ∧
    ∀ N : ℕ, G.order + 3 < N → G.centre.broad < N →
      ∃ (reserve : ℝ) (nonnegative : 0 ≤ reserve) (jets : ℕ),
        ∀ Q : PacketRequest m (n + q) k (Fin.append b u),
          (∀ j, Q.maximumJoinEpsilon j ≤ cap j) → ∃ side : ℝ, ∀ cut : ℝ,
            G.PreparedRoomWindowSheetsAtCutWithReference σ Q N (G.order + 3) cut U side cap jets ρ 0
              reserve nonnegative

set_option maxHeartbeats 3200000 in
theorem commonReferencedSheets (G : SheetGraph X L weight) (σ : G.SheetRoom)
    (points : X.square.CommonPointReads)
    (roots : G.CommonBranchWindows weight G.sidePower G.outer)
    (reads : G.CommonBranchWindows 0 4 3)
    {ρ : ℝ} (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ) : G.CommonReferencedSheets σ ρ := by
  obtain ⟨capRoot, VRoot, capRoot0, openRoot, inRoot, rootPlan⟩ := roots
  obtain ⟨capRead, VRead, capRead0, openRead, inRead, readPlan⟩ := reads
  obtain ⟨rRoot, ηRoot, rRoot0, ηRoot0, margin⟩ := squareMargin P
  obtain ⟨rRead, ηRead, rRead0, ηRead0, square⟩ := (CoreSquare.ofSystem S).squareRead_uniform
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  obtain ⟨VBranch, openBranch, inBranch, branchAt⟩ :=
    points.branch S.contextData.regime X.level_nonneg region G.room G.wide
      (lt_min one_pos (by positivity) : (0 : ℝ) < min 1 (rRoot / 4))
  obtain ⟨VPosition, jetP, openPosition, inPosition, position⟩ :=
    exists_branchPosition X S.contextData.regime G.room G.wide G.order (lt_min rRead0 ρ0)
  let V := ((VRoot ∩ (VBranch ∩ ball b (rRoot / 4))) ∩ G.centre.room) ∩ (VRead ∩ VPosition)
  let cap (j : Fin m) := min (capRoot j / 16) (capRead j / 16)
  refine ⟨cap, V, fun j => lt_min (div_pos (capRoot0 j) (by norm_num)) (div_pos (capRead0 j) (by norm_num)),
    ((openRoot.inter (openBranch.inter isOpen_ball)).inter G.scheme.room_open).inter (openRead.inter openPosition),
    ⟨⟨⟨inRoot, inBranch, mem_ball_self (by positivity)⟩, G.scheme.room_contains⟩, inRead, inPosition⟩, ?_⟩
  intro N mid deep
  obtain ⟨jetB, branch⟩ := branchAt (max N (G.centre.order + 1))
  let extra := max (max jetB jetP) (max 2 (max N (G.centre.order + 1)))
  obtain ⟨rootReserve, jetRoot, rootReserve0, atRoot⟩ := rootPlan N
  obtain ⟨readReserve, jetRead, readReserve0, atRead⟩ := readPlan (N + 1)
  let reserve := max rootReserve readReserve
  refine ⟨reserve, rootReserve0.trans (le_max_left _ _), max (max jetRoot jetRead) extra, ?_⟩
  intro Qold _
  obtain ⟨QRoot, backRoot, heldRoot, rootWords, sideRoot, joinRoot, joinRoot0, serveRoot⟩ := atRoot Qold.backstep
  obtain ⟨QRead, backRead, heldRead, readWords, sideRead, joinRead, joinRead0, serveRead⟩ := atRead Qold.backstep
  refine ⟨max weight (max sideRoot sideRead), ?_⟩
  intro cut R ι A prepared sideFits angles _ jet taylor _ time fam _
  have fitRoot (j : Fin m) : R.maximumJoinEpsilon j ≤ joinRoot j := by
    have low := (angles j).trans (min_le_left (capRoot j / 16) (capRead j / 16))
    have high := (heldRoot j).2.trans ((joinRoot0 j).2 (heldRoot j).1)
    linarith
  have fitRead (j : Fin m) : R.maximumJoinEpsilon j ≤ joinRead j := by
    have low := (angles j).trans (min_le_right (capRoot j / 16) (capRead j / 16))
    have high := (heldRead j).2.trans ((joinRead0 j).2 (heldRead j).1)
    linarith
  have fits {r : ℕ} (h : max (max jetRoot jetRead) extra ≤ r) : jetRoot ≤ r ∧ jetRead ≤ r ∧ extra ≤ r :=
    ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h), (le_max_right _ _).trans ((le_max_left _ _).trans h),
      (le_max_right _ _).trans h⟩
  have root := serveRoot R ((add_le_add_left time _).trans_lt backRoot) ((le_max_left _ _).trans ((le_max_right _ _).trans sideFits))
    fitRoot A (prepared.smallerReserve rootReserve0 (le_max_left _ _)) (fits jet).1 (fits taylor).1
    fam.tuned fam.taylor G.outer G.outer_power fam.powers
  have read := serveRead R ((add_le_add_left time _).trans_lt backRead) ((le_max_right _ _).trans ((le_max_right _ _).trans sideFits))
    fitRead A (prepared.smallerReserve readReserve0 (le_max_right _ _)) (fits jet).2.1 (fits taylor).2.1
    fam.tuned fam.taylor G.outer G.outer_power fam.powers
  exact exists_roomFamilySheets_atCut X S.contextData.regime G.room G.wide G.scheme G.exponent G.fine G.centred
    le_rfl mid deep (M := N) (by omega) σ.realDomain σ.tagged rRoot0 ηRoot0 margin rRead0 ηRead0 square seams branch position
    rootWords readWords A ((le_max_left _ _).trans sideFits) fam.powers fam.tuned fam.taylor (fits jet).2.2
    (fits taylor).2.2 root read

set_option maxHeartbeats 3200000 in
theorem commonSheets (G : SheetGraph X L weight) (σ : G.SheetRoom)
    (points : X.square.CommonPointReads)
    (roots : G.CommonBranchWindows weight G.sidePower G.outer)
    (reads : G.CommonBranchWindows 0 4 3) : G.CommonSheets σ := by
  obtain ⟨ρ, ρ0, seams⟩ := exists_limitSeam_uniform P
  obtain ⟨cap, U, pos, opened, centre, schedule⟩ := G.commonReferencedSheets σ points roots reads ρ0 seams
  refine ⟨cap, U, pos, opened, centre, fun N mid deep => ?_⟩
  obtain ⟨reserve, reserve0, jets, atRequest⟩ := schedule N mid deep
  refine ⟨reserve, reserve0, jets, ρ, ρ0, fun Q angles cut => ?_⟩
  obtain ⟨side, atCut⟩ := atRequest Q angles
  refine ⟨side, ?_⟩
  intro R ι A prepared sideFits small old jet taylor exactCut time fam _ _ terminal box
  have ref := prepared.toSheetReference (prepared.retainsFringe_of_terminal terminal)
  exact atCut cut A ref sideFits small old jet taylor exactCut
    ((le_add_of_nonneg_right reserve0).trans time.le) fam box

#print axioms commonReferencedSheets
#print axioms commonSheets

end Hilbert16.CleanRoom.SheetGraph
