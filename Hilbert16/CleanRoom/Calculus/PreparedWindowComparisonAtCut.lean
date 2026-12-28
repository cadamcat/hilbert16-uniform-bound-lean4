import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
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
import Hilbert16.CleanRoom.Calculus.BranchPointReads
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.BranchTubes
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FreeColumnAllOrders
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedBeforeReserve
import Hilbert16.CleanRoom.Calculus.PreparedComparisonMixed
import Hilbert16.CleanRoom.Calculus.PreparedRoomSheets
import Hilbert16.CleanRoom.Calculus.RecordedComparisonBackstep
import Hilbert16.CleanRoom.Calculus.RecordedComparisonRealColumns
import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetComparisonRequestRoom
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowComparisonAdmission
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
/-! # Finite controls for the prepared sheet family
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:46–77,663–709,795–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- At the scheduled word set the working orders can pay the bounds of
its native answers before the backstep and retained angles are chosen. -/
def windowWordRequest (m k : ℕ) {d : ℕ} (c : Space d) (words orders : ℕ) (backstep : ℝ)
    (held : Finset (Fin m)) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j) : PacketRequest m d k c :=
  { wordRequest m k c words backstep held positive with
    jetOrder := orders
    taylorOrder := orders }

/-- At the scheduled finite word order, choose the angle ceiling and reserve
before giving the old request its backstep. Each scheduled room provides
the branch points at the shorter reading cut. -/
def PreparedWindowBranchSchedule {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (J : ℕ) (power weight₀ power₀ outer : ℝ)
    (words : ℕ) (held : Finset (Fin m)) : Prop :=
  ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (reserve : ℝ) (orders : ℕ), 0 ≤ reserve ∧
    ∀ (β : ℝ) {angles : Fin m → ℝ} (angles0 : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
      let Q := windowWordRequest m k (Fin.append b u) words orders β held angles0
      ∃ (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
        (∀ j, 0 < join j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * join j)) ∧
        ∀ (R : PacketRequest m n k b), R.backstep + reserve < Q.backstep →
          side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
          ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
            (prepared : PreparedBeforeData A reserve nonnegative),
            jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
            Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
            ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) → prepared.RetainsFringe →
              BranchPointReads X room B mark Q J weight₀ power₀ outer V 0 A

/-- Use the two scheduled branch readers to produce the band sheets and
their derivative and seam estimates at the reading cut. -/
theorem exists_preparedWindowRoomSheetPlan {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J : ℕ} {power : ℝ}
    {Y : CentreScheme F n q}
    (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power) (fine : J + 3 ≤ Y.broad)
    (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N) (deep : Y.broad < N)
    {M : ℕ} (M1 : 1 ≤ M) {weight₀ power₀ outer : ℝ} (less : outer < power)
    (held : Finset (Fin m))
    (rootSchedule : PreparedWindowBranchSchedule X room B old J power weight₀ power₀ outer N held)
    (readSchedule : PreparedWindowBranchSchedule X room B old J power 0 4 3 (M + 1) held)
    (src : Set (Space (n + k))) {tag : Tag}
    (tagged : ∀ y ∈ src, W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag) :
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ reserve : ℝ, 0 ≤ reserve ∧
      ∀ (β : ℝ) {ceiling : Fin m → ℝ}, (ceiling0 : ∀ j, 0 < ceiling j) → (∀ j, 4 * ceiling j ≤ cap j) →
      ∃ (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (ρ : ℝ),
        IsOpen V ∧ b ∈ V ∧ (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧ 0 < ρ ∧
        ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
          (P : PreparedBeforeData A reserve nonnegative),
          R.backstep ≤ β → side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
          jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
          Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
          (∀ i, (A.test i).geometry.sidePower ≤ outer) → P.RetainsFringe →
          ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
            RoomFamilySheets S src W.chart room B Y old tag V A weight₀ power₀ N broad M ρ broadRadius C p 0 := by
  classical
  obtain ⟨capRoot, capRoot0, rootReserve, rootOrders, rootReserve0, rootPlan⟩ := rootSchedule
  obtain ⟨capRead, capRead0, readReserve, readOrders, readReserve0, readPlan⟩ := readSchedule
  let reserve := max rootReserve readReserve
  let cap (j : Fin m) := min (capRoot j / 4) (capRead j / 4)
  have cap0 (j : Fin m) : 0 < cap j := lt_min (div_pos (capRoot0 j) four_pos) (div_pos (capRead0 j) four_pos)
  refine ⟨cap, cap0, reserve, rootReserve0.trans (le_max_left _ _), fun β {ceiling} ceiling0 capped => ?_⟩
  have oldAngles (j : Fin m) : 0 < 16 * ceiling j := mul_pos (by norm_num) (ceiling0 j)
  let QRoot := windowWordRequest m k (Fin.append b u) N rootOrders (β + reserve) held oldAngles
  let QRead := windowWordRequest m k (Fin.append b u) (M + 1) readOrders (β + reserve) held oldAngles
  have cappedRoot (j : Fin m) : QRoot.maximumJoinEpsilon j ≤ capRoot j := by
    have h := (capped j).trans (min_le_left (capRoot j / 4) (capRead j / 4))
    change 16 * ceiling j ≤ capRoot j
    linarith
  have cappedRead (j : Fin m) : QRead.maximumJoinEpsilon j ≤ capRead j := by
    have h := (capped j).trans (min_le_right (capRoot j / 4) (capRead j / 4))
    change 16 * ceiling j ≤ capRead j
    linarith
  obtain ⟨VRoot, sideRoot, joinRoot, jetRoot, openRoot, inRoot, joinRoot0, rootReads⟩ := rootPlan (β + reserve) oldAngles cappedRoot
  obtain ⟨VRead, sideRead, joinRead, jetRead, openRead, inRead, joinRead0, sheetReads⟩ := readPlan (β + reserve) oldAngles cappedRead
  obtain ⟨V, extra, ρ, openV, inV, ρ0, assemble⟩ :=
    exists_roomFamilySheets_readingRoom (old := old) (weight₀ := weight₀) (power₀ := power₀) (outer := outer)
      X anchors room B scheme exponent fine centred low mid deep M1 src tagged openRoot inRoot openRead inRead
  let side := max weight₀ (max sideRoot sideRead)
  let join (j : Fin m) := min (joinRoot j) (joinRead j)
  refine ⟨V, side, join, max (max jetRoot jetRead) extra, ρ, openV, inV, ?_, ρ0, ?_⟩
  · intro j
    refine ⟨lt_min (joinRoot0 j).1 (joinRead0 j).1, fun h => ?_⟩
    have r := (joinRoot0 j).2 h
    have s := (joinRead0 j).2 h
    change 16 * ceiling j ≤ 16 * joinRoot j at r
    change 16 * ceiling j ≤ 16 * joinRead j at s
    exact le_min (by linarith) (by linarith)
  intro R ι A nonnegative prepared back weight angles jet taylor tuned control powers fringe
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
    (fun j => (angles j).trans (min_le_left _ _)) A root (fits jet).1 (fits taylor).1 tuned control outer less
    powers (fringe.smallerReserve rootReserve0 (le_max_left _ _))
  have atSheets := sheetReads R paysRead ((le_max_right _ _).trans ((le_max_right _ _).trans weight))
    (fun j => (angles j).trans (min_le_right _ _)) A read (fits jet).2.1 (fits taylor).2.1 tuned control outer less
    powers (fringe.smallerReserve readReserve0 (le_max_right _ _))
  exact assemble (QRoot := QRoot) (QRead := QRead)
    (fun _ short => mem_wordRequest (m := m) (k := k) (c := Fin.append b u) (N := N)
      (β := β + reserve) (held := held) (ceiling0 := oldAngles) short)
    (fun _ short => mem_wordRequest (m := m) (k := k) (c := Fin.append b u) (N := M + 1)
      (β := β + reserve) (held := held) (ceiling0 := oldAngles) short) A ((le_max_left _ _).trans weight) powers tuned control
    (fits jet).2.2 (fits taylor).2.2 atRoots atSheets

#print axioms exists_preparedWindowRoomSheetPlan

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- Serve the selected low-power fields through the recorded roots, using
bounded original windows for both old reads. -/
theorem preparedWindowComparisonOnLowPowers_of_schedules (G : SheetGraph X L weight)
    {broad identify : ℕ} (broad0 : G.order + 3 ≤ broad) (identify0 : broad ≤ identify)
    (accuracy r T : ℕ)
    (rootSchedule : PreparedWindowBranchSchedule X G.room G.wide G.old G.order G.power
      weight G.sidePower G.outer (identify + accuracy + G.centre.broad + r + 1) Finset.univ)
    (readSchedule : PreparedWindowBranchSchedule X G.room G.wide G.old G.order G.power
      0 4 3 ((identify + accuracy + G.centre.broad + r + 1) + T + 1) Finset.univ) :
    G.PreparedComparisonOnLowPowers (fun A => WindowAdmittedFamily G.branch A) broad identify accuracy r T := by
  let N := identify + accuracy + G.centre.broad + r + 1
  let M := N + T
  obtain ⟨cap, cap0, reserve, reserve0, roomSheets⟩ :=
    exists_preparedWindowRoomSheetPlan X S.contextData.regime G.room G.wide
      (J := G.order) G.scheme G.exponent G.fine G.centred
      (broad := broad) (N := N) broad0 (by dsimp [N]; omega) (by dsimp [N]; omega)
      (M := M) (by dsimp [M, N]; omega) G.outer_power
      Finset.univ rootSchedule readSchedule (productSet G.box (farFree F G.level)) G.wideTagged
  let ceiling (j : Fin m) : ℝ := cap j / 4
  have ceiling0 (j : Fin m) : 0 < ceiling j := div_pos (cap0 j) four_pos
  have capped (j : Fin m) : 4 * ceiling j ≤ cap j := by dsimp [ceiling]; linarith
  obtain ⟨U, realJets, openU, baseU, _, realColumns⟩ :=
    G.exists_comparisonRealColumns X.reads S.contextData.regime N
  refine ⟨ceiling, ceiling0, reserve, reserve0, fun demand germ lengths angles => ?_⟩
  obtain ⟨V, side, join, jets, ρ, openV, baseV, join0, ρ0, sheets⟩ :=
    roomSheets demand.backstep ceiling0 capped
  let orders := max jets realJets
  obtain ⟨room, prepared, inBox, limit, jet, taylor, sideQ⟩ := G.exists_preparedComparisonRoom
    demand germ (N := N) (r := r) (accuracy := accuracy) (identify := identify)
    (by dsimp [N]; omega) (by dsimp [N]; omega) orders side (openV.inter openU) ⟨baseV, baseU⟩ ρ0
  let Q := workingRequestIn demand room side (max (N + r + 2) orders) (max N orders)
  refine ⟨Q, N, prepared, rfl, fun ι A admitted powers nonnegative earlier fringe => ?_⟩
  have fam : G.Family A := ⟨admitted.tuned, admitted.references, admitted.free, admitted.angular, admitted.taylor, powers⟩
  have fitV : G.InBox Q V := fun x hx => ⟨(inBox x hx).1.1, (inBox x hx).2⟩
  have fitU (x : Space n) (hx : Blueprint.complexify x ∈ Q.ordinary.larger) : x ∈ U :=
    (inBox x hx).1.2
  obtain ⟨radius, C, c, rad0, C0, c0, recorded⟩ := sheets A earlier le_rfl sideQ
    (fun j => (angles j).trans ((join0 j).2 (Finset.mem_univ _)))
    ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor) admitted.tuned admitted.taylor powers fringe
  obtain ⟨D, small, farR, D0, commonR, cols⟩ := realColumns A
    ((le_max_right _ _).trans jet) ((le_max_right _ _).trans taylor) admitted.tuned fitU
  have words : ∀ word ∈ Q.derivatives, word.length ≤ M := fun word mem =>
    (lengths word mem).trans (Nat.le_add_left _ _)
  have enough : N + r + 2 ≤ Q.jetOrder := prepared.2.2.1.2.2.1
  obtain ⟨far, K, common, K0, served⟩ :=
    fam.comparisonServed_of_roomSheets_at_rate (r := r) fitV recorded (H := ⟨[]⟩)
      (fun _ h => False.elim (List.not_mem_nil h)) comparisonSheetCoverage_at_cut C0 D0 commonR cols
      words (by dsimp [N]; omega) (Nat.le_add_right _ _)
      (by omega) prepared.2.2.1.2.2.2 limit
  exact ⟨far, radius, K, c, small, common, rad0, K0, c0, served⟩

#print axioms preparedWindowComparisonOnLowPowers_of_schedules

end Hilbert16.CleanRoom.SheetGraph
