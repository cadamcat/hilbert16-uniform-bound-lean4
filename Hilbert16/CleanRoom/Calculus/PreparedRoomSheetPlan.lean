import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.BranchPointReads
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.BranchTubes
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FiberTube
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FreeColumnAllOrders
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedBeforeReserve
import Hilbert16.CleanRoom.Calculus.PreparedBranchReadPlan
import Hilbert16.CleanRoom.Calculus.PreparedRoomSheets
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.ExponentialMonomial.SeriesTail
/-! # Finite controls for the prepared sheet family
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:46–77,663–709,795–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- Choose the common angle ceiling, reserve and real room of a sheet
calculation before receiving the reading family. The two old requests
read respectively the roots and their differentiated seams. -/
theorem exists_preparedRoomSheetPlan {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order J : ℕ} {power : ℝ}
    (leads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart power old) (serve : ServesFrame W.chart old order power)
    (orders : order ≤ J) (sharp : 7 ≤ order) {Y : CentreScheme F n q}
    (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power) (fine : J + 3 ≤ Y.broad)
    (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N) (deep : Y.broad < N)
    {M : ℕ} (M1 : 1 ≤ M) {weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀)
    (top : power₀ ≤ 4) (lowPower : 2 ≤ power₀) (less : outer < power)
    (held : Finset (Fin m)) (src : Set (Space (n + k))) {tag : Tag}
    (tagged : ∀ y ∈ src, W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag) :
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ reserve : ℝ, 0 ≤ reserve ∧
      ∀ (β : ℝ) {ceiling : Fin m → ℝ}, (ceiling0 : ∀ j, 0 < ceiling j) → (∀ j, 4 * ceiling j ≤ cap j) →
      ∃ (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (ρ : ℝ),
        IsOpen V ∧ b ∈ V ∧ (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧ 0 < ρ ∧
        ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
          (P : PreparedBeforeData A reserve nonnegative),
          R.backstep ≤ β → side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
          jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
          Nonempty (OrdinaryTaylorControl A R.taylorOrder) → SlowForward A →
          (∀ i, (A.test i).geometry.sidePower ≤ outer) → P.RetainsFringe →
          ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
            RoomFamilySheets S src W.chart room B Y old tag V A weight₀ power₀ N broad M ρ broadRadius C p 0 := by
  classical
  let base := wordRequest m k (Fin.append b u) 0 0 held fun _ => (one_pos : (0 : ℝ) < 1)
  have domains : OrdinaryRequirementsAtGerm base := fun U h => absurd h List.not_mem_nil
  obtain ⟨capRoot, capRoot0, rootPlan⟩ :=
    exists_preparedBranchReadPlan X leads anchors room B serve orders base domains
      (branchWordOrderBound m k (Fin.append b u) N) sharp weight0 strict top lowPower
  obtain ⟨capRead, capRead0, readPlan⟩ :=
    exists_preparedBranchReadPlan X leads anchors room B serve orders base domains
      (branchWordOrderBound m k (Fin.append b u) (M + 1)) sharp (weight₀ := 0) (power₀ := 4) (outer := 3)
      le_rfl (by norm_num) le_rfl (by norm_num)
  obtain ⟨rootReserve, rootReserve0, rootPlan⟩ :=
    rootPlan (wordRequest m k (Fin.append b u) N 0 held fun _ => (one_pos : (0 : ℝ) < 1))
      (wordRequest_keeps (Nat.zero_le N) _ _) (wordRequest_ordersBelow _)
  obtain ⟨readReserve, readReserve0, readPlan⟩ :=
    readPlan (wordRequest m k (Fin.append b u) (M + 1) 0 held fun _ => (one_pos : (0 : ℝ) < 1))
      (wordRequest_keeps (Nat.zero_le (M + 1)) _ _) (wordRequest_ordersBelow _)
  let reserve := max rootReserve readReserve
  let cap (j : Fin m) := min (capRoot j / 4) (capRead j / 4)
  have cap0 (j : Fin m) : 0 < cap j := lt_min (div_pos (capRoot0 j) four_pos) (div_pos (capRead0 j) four_pos)
  obtain ⟨rRoot, ηRoot, rRoot0, ηRoot0, margin⟩ := squareMargin P
  obtain ⟨rRead, ηRead, rRead0, ηRead0, square⟩ := (CoreSquare.ofSystem S).squareRead_uniform
  obtain ⟨ρ, ρ0, seams⟩ := exists_limitSeam_uniform P
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  obtain ⟨VBranch, jetB, openBranch, inBranch, branch⟩ :=
    X.square.branchTestJets X.reads anchors X.level_nonneg region room B (max N (Y.order + 1))
      (lt_min one_pos (by positivity) : (0 : ℝ) < min 1 (rRoot / 4))
  obtain ⟨VPosition, jetP, openPosition, inPosition, position⟩ :=
    exists_branchPosition X anchors room B J (lt_min rRead0 ρ0)
  refine ⟨cap, cap0, reserve, rootReserve0.trans (le_max_left _ _), fun β {ceiling} ceiling0 capped => ?_⟩
  have oldAngles (j : Fin m) : 0 < 16 * ceiling j := mul_pos (by norm_num) (ceiling0 j)
  let QRoot := wordRequest m k (Fin.append b u) N (β + reserve) held oldAngles
  let QRead := wordRequest m k (Fin.append b u) (M + 1) (β + reserve) held oldAngles
  have cappedRoot (j : Fin m) : QRoot.maximumJoinEpsilon j ≤ capRoot j := by
    have h := (capped j).trans (min_le_left (capRoot j / 4) (capRead j / 4))
    change 16 * ceiling j ≤ capRoot j
    linarith
  have cappedRead (j : Fin m) : QRead.maximumJoinEpsilon j ≤ capRead j := by
    have h := (capped j).trans (min_le_right (capRoot j / 4) (capRead j / 4))
    change 16 * ceiling j ≤ capRead j
    linarith
  obtain ⟨VRoot, sideRoot, joinRoot, jetRoot, openRoot, inRoot, joinRoot0, rootReads⟩ := rootPlan QRoot
    (wordRequest_sameBeforeCeiling 0 (β + reserve) held _ oldAngles) cappedRoot (wordRequest_gaps oldAngles)
  obtain ⟨VRead, sideRead, joinRead, jetRead, openRead, inRead, joinRead0, sheetReads⟩ := readPlan QRead
    (wordRequest_sameBeforeCeiling 0 (β + reserve) held _ oldAngles) cappedRead (wordRequest_gaps oldAngles)
  let V := ((VRoot ∩ (VBranch ∩ ball b (rRoot / 4))) ∩ Y.room) ∩ (VRead ∩ VPosition)
  let side := max weight₀ (max sideRoot sideRead)
  let join (j : Fin m) := min (joinRoot j) (joinRead j)
  let extra := max (max jetB jetP) (max 2 (max N (Y.order + 1)))
  refine ⟨V, side, join, max (max jetRoot jetRead) extra, ρ, ?_, ?_, ?_, ρ0, ?_⟩
  · exact ((openRoot.inter (openBranch.inter isOpen_ball)).inter scheme.room_open).inter (openRead.inter openPosition)
  · exact ⟨⟨⟨inRoot, inBranch, mem_ball_self (by positivity)⟩, scheme.room_contains⟩, inRead, inPosition⟩
  · intro j
    refine ⟨lt_min (joinRoot0 j).1 (joinRead0 j).1, fun h => ?_⟩
    have r := (joinRoot0 j).2 h
    have s := (joinRead0 j).2 h
    change 16 * ceiling j ≤ 16 * joinRoot j at r
    change 16 * ceiling j ≤ 16 * joinRead j at s
    exact le_min (by linarith) (by linarith)
  intro R ι A nonnegative prepared back weight angles jet taylor tuned control slow powers fringe
  let root := prepared.smallerReserve rootReserve0 (le_max_left _ _)
  let read := prepared.smallerReserve readReserve0 (le_max_right _ _)
  have paysRoot : R.backstep + rootReserve < QRoot.backstep :=
    (add_le_add back (le_max_left _ _)).trans_lt ((lt_add_one (β + reserve)).trans_le (le_max_right _ _))
  have paysRead : R.backstep + readReserve < QRead.backstep :=
    (add_le_add back (le_max_right _ _)).trans_lt ((lt_add_one (β + reserve)).trans_le (le_max_right _ _))
  have fits {r : ℕ} (h : max (max jetRoot jetRead) extra ≤ r) : jetRoot ≤ r ∧ jetRead ≤ r ∧ extra ≤ r :=
    ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h), (le_max_right _ _).trans ((le_max_left _ _).trans h),
      (le_max_right _ _).trans h⟩
  have atRoots := rootReads R paysRoot ((le_max_left _ _).trans ((le_max_right _ _).trans weight))
    (fun j => (angles j).trans (min_le_left _ _)) A root (fits jet).1 (fits taylor).1 tuned control slow outer less
    powers (fringe.smallerReserve rootReserve0 (le_max_left _ _))
  have atSheets := sheetReads R paysRead ((le_max_right _ _).trans ((le_max_right _ _).trans weight))
    (fun j => (angles j).trans (min_le_right _ _)) A read (fits jet).2.1 (fits taylor).2.1 tuned control slow outer less
    powers (fringe.smallerReserve readReserve0 (le_max_right _ _))
  exact exists_roomFamilySheets_atCut X anchors room B scheme exponent fine centred low mid deep M1 src tagged
    rRoot0 ηRoot0 margin rRead0 ηRead0 square seams branch position (QRoot := QRoot) (QRead := QRead)
    (fun _ short => mem_wordRequest short)
    (fun _ short => mem_wordRequest short) A ((le_max_left _ _).trans weight) powers tuned control
    (fits jet).2.2 (fits taylor).2.2 atRoots atSheets

#print axioms exists_preparedRoomSheetPlan

end Hilbert16.CleanRoom
