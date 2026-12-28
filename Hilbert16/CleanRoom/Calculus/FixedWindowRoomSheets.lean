import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.BranchPointReads
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.BranchTubes
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FixedWindowEquationBranchReads
import Hilbert16.CleanRoom.Calculus.FreeColumnAllOrders
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedBeforeReserve
import Hilbert16.CleanRoom.Calculus.PreparedRoomSheets
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExponentialMonomial.SeriesTail
/-! # Short-cut room sheets on two reserved native classes
Source: `03-separation.tex:91–147,191–205`; `04-calculus.tex:46–77,795–939`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- A fixed room schedule gives the same real neighbourhood and jet budget
for the actual requests of one finite word set. -/
def PreparedWindowBranchRoomSchedule {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    (old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (J : ℕ) (power weight₀ power₀ outer : ℝ)
    (words : ℕ) (held : Finset (Fin m)) : Prop :=
  ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (reserve : ℝ) (paidOrder : ℕ), 0 ≤ reserve ∧
    ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
      ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
        let Q := windowWordRequest m k (Fin.append b u) words paidOrder β held positive
        WindowBranchReadsOnRequest X room B old J power weight₀ power₀ outer Q V jets reserve

/-- A fixed room schedule for a given type of earlier reference. -/
def PreparedWindowBranchRoomScheduleUsing {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    (old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (J : ℕ) (power weight₀ power₀ outer : ℝ)
    (Reference : {R : PacketRequest m n k b} → {ι : Type} → ControlledPacketTests F b R ι →
      (r : ℝ) → 0 ≤ r → Type)
    (words : ℕ) (held : Finset (Fin m)) : Prop :=
  ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (reserve : ℝ) (paidOrder : ℕ), 0 ≤ reserve ∧
    ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
      ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
        let Q := windowWordRequest m k (Fin.append b u) words paidOrder β held positive
        WindowBranchReadsUsing X room B old J power weight₀ power₀ outer Reference Q V jets reserve

/-- Include the fringe receipt with the full prepared reference. -/
theorem PreparedWindowBranchRoomSchedule.withFringes
    {S : RealSquarePacketSystem P} {W : WideChart S.context} {X : WideSquare S W}
    {room : CoreRoom X.square} {B : RealOrdinaryBranch room.problem}
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J : ℕ} {power weight₀ power₀ outer : ℝ}
    {words : ℕ} {held : Finset (Fin m)}
    (schedule : PreparedWindowBranchRoomSchedule X room B old J power weight₀ power₀ outer words held) :
    PreparedWindowBranchRoomScheduleUsing X room B old J power weight₀ power₀ outer
      (fun {_ _} A r h => { D : PreparedBeforeData A r h // D.RetainsFringe }) words held := by
  obtain ⟨cap, positive, reserve, paid, nonnegative, V, jets, opened, germ, read⟩ := schedule
  refine ⟨cap, positive, reserve, paid, nonnegative, V, jets, opened, germ, fun β {angles} h below => ?_⟩
  obtain ⟨side, join, joins, reads⟩ := read β h below
  refine ⟨side, join, joins, fun R short weight angles ι A nonnegative prepared jet taylor tuned control inner less powers => ?_⟩
  exact reads R short weight angles A prepared.1 jet taylor tuned control inner less powers prepared.2

/-- The two native classes choose one real room, jet budget and seam radius.
At each later choice of the old backstep and retained angles they serve
the sheets, derivatives and seams of the same prepared reading. -/
theorem exists_preparedWindowRoomSheetPlanForClasses_using {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J : ℕ} {power : ℝ}
    {Y : CentreScheme F n q}
    (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power) (fine : J + 3 ≤ Y.broad)
    (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N) (deep : Y.broad < N)
    {M : ℕ} (M1 : 1 ≤ M) {weight₀ power₀ outer : ℝ} (less : outer < power)
    {ρ : ℝ} (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ)
    {Reference : {R : PacketRequest m n k b} → {ι : Type} → ControlledPacketTests F b R ι →
      (r : ℝ) → 0 ≤ r → Type}
    (shorten : ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
      {current next : ℝ} {current0 : 0 ≤ current}, Reference A current current0 →
      ∀ next0 : 0 ≤ next, next ≤ current → Reference A next next0)
    (held : Finset (Fin m))
    (rootSchedule : PreparedWindowBranchRoomScheduleUsing X room B old J power weight₀ power₀ outer Reference N held)
    (readSchedule : PreparedWindowBranchRoomScheduleUsing X room B old J power 0 4 3 Reference (M + 1) held)
    (src : Set (Space (n + k))) {tag : Tag}
    (tagged : ∀ y ∈ src, W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag) :
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (reserve : ℝ), 0 ≤ reserve ∧
      ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
        ∀ (β : ℝ) {ceiling : Fin m → ℝ}, (ceiling0 : ∀ j, 0 < ceiling j) → (∀ j, 4 * ceiling j ≤ cap j) →
          ∃ (side : ℝ) (join : Fin m → ℝ),
            (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧
            ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
              (prepared : Reference A reserve nonnegative),
              R.backstep ≤ β → side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
              jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
              Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
              (∀ i, (A.test i).geometry.sidePower ≤ outer) →
              ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
                RoomFamilySheets S src W.chart room B Y old tag V A weight₀ power₀ N broad M ρ broadRadius C p 0 := by
  obtain ⟨capRoot, capRoot0, rootReserve, rootOrders, rootReserve0, VRoot, jetRoot, openRoot, inRoot, rootPlan⟩ :=
    rootSchedule
  obtain ⟨capRead, capRead0, readReserve, readOrders, readReserve0, VRead, jetRead, openRead, inRead, readPlan⟩ :=
    readSchedule
  let reserve := max rootReserve readReserve
  let cap (j : Fin m) := min (capRoot j / 4) (capRead j / 4)
  have cap0 (j : Fin m) : 0 < cap j := lt_min (div_pos (capRoot0 j) four_pos) (div_pos (capRead0 j) four_pos)
  obtain ⟨V, extra, openV, inV, assemble⟩ :=
    exists_roomFamilySheets_readingRoom_atRadius (old := old) (weight₀ := weight₀) (power₀ := power₀) (outer := outer)
      X anchors room B scheme exponent fine centred low mid deep M1 src tagged ρ0 seams openRoot inRoot openRead inRead
  refine ⟨cap, cap0, reserve, rootReserve0.trans (le_max_left _ _), V, max (max jetRoot jetRead) extra,
    openV, inV, fun β {ceiling} ceiling0 capped => ?_⟩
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
  obtain ⟨sideRoot, joinRoot, joinRoot0, rootReads⟩ := rootPlan (β + reserve) oldAngles cappedRoot
  obtain ⟨sideRead, joinRead, joinRead0, sheetReads⟩ := readPlan (β + reserve) oldAngles cappedRead
  let side := max weight₀ (max sideRoot sideRead)
  let join (j : Fin m) := min (joinRoot j) (joinRead j)
  refine ⟨side, join, ?_, ?_⟩
  · intro j
    refine ⟨lt_min (joinRoot0 j).1 (joinRead0 j).1, fun h => ?_⟩
    have r := (joinRoot0 j).2 h
    have s := (joinRead0 j).2 h
    change 16 * ceiling j ≤ 16 * joinRoot j at r
    change 16 * ceiling j ≤ 16 * joinRead j at s
    exact le_min (by linarith) (by linarith)
  intro R ι A nonnegative prepared back weight angles jet taylor tuned control powers
  let root := shorten prepared rootReserve0 (le_max_left _ _)
  let read := shorten prepared readReserve0 (le_max_right _ _)
  have paysRoot : R.backstep + rootReserve < QRoot.backstep :=
    (add_le_add back (le_max_left _ _)).trans_lt ((lt_add_one (β + reserve)).trans_le (le_max_right _ _))
  have paysRead : R.backstep + readReserve < QRead.backstep :=
    (add_le_add back (le_max_right _ _)).trans_lt ((lt_add_one (β + reserve)).trans_le (le_max_right _ _))
  have fits {r : ℕ} (h : max (max jetRoot jetRead) extra ≤ r) : jetRoot ≤ r ∧ jetRead ≤ r ∧ extra ≤ r :=
    ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h), (le_max_right _ _).trans ((le_max_left _ _).trans h),
      (le_max_right _ _).trans h⟩
  have atRoots := rootReads R paysRoot ((le_max_left _ _).trans ((le_max_right _ _).trans weight))
    (fun j => (angles j).trans (min_le_left _ _)) A root (fits jet).1 (fits taylor).1 tuned control outer less
    powers
  have atSheets := sheetReads R paysRead ((le_max_right _ _).trans ((le_max_right _ _).trans weight))
    (fun j => (angles j).trans (min_le_right _ _)) A read (fits jet).2.1 (fits taylor).2.1 tuned control outer less
    powers
  exact assemble (QRoot := QRoot) (QRead := QRead)
    (fun _ short => mem_wordRequest (m := m) (k := k) (c := Fin.append b u) (N := N)
      (β := β + reserve) (held := held) (ceiling0 := oldAngles) short)
    (fun _ short => mem_wordRequest (m := m) (k := k) (c := Fin.append b u) (N := M + 1)
      (β := β + reserve) (held := held) (ceiling0 := oldAngles) short) A ((le_max_left _ _).trans weight) powers tuned control
    (fits jet).2.2 (fits taylor).2.2 atRoots atSheets

/-- The selected room and radius for the full prepared family. -/
theorem exists_preparedWindowRoomSheetPlanForClasses_atRadius {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J : ℕ} {power : ℝ}
    {Y : CentreScheme F n q}
    (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power) (fine : J + 3 ≤ Y.broad)
    (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N) (deep : Y.broad < N)
    {M : ℕ} (M1 : 1 ≤ M) {weight₀ power₀ outer : ℝ} (less : outer < power)
    {ρ : ℝ} (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ)
    (held : Finset (Fin m))
    (rootSchedule : PreparedWindowBranchRoomSchedule X room B old J power weight₀ power₀ outer N held)
    (readSchedule : PreparedWindowBranchRoomSchedule X room B old J power 0 4 3 (M + 1) held)
    (src : Set (Space (n + k))) {tag : Tag}
    (tagged : ∀ y ∈ src, W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag) :
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (reserve : ℝ), 0 ≤ reserve ∧
      ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
        ∀ (β : ℝ) {ceiling : Fin m → ℝ}, (ceiling0 : ∀ j, 0 < ceiling j) → (∀ j, 4 * ceiling j ≤ cap j) →
          ∃ (side : ℝ) (join : Fin m → ℝ),
            (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧
            ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
              (P : PreparedBeforeData A reserve nonnegative),
              R.backstep ≤ β → side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
              jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
              Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
              (∀ i, (A.test i).geometry.sidePower ≤ outer) → P.RetainsFringe →
              ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
                RoomFamilySheets S src W.chart room B Y old tag V A weight₀ power₀ N broad M ρ broadRadius C p 0 := by
  obtain ⟨cap, cap0, reserve, reserve0, V, jets, opened, germ, read⟩ :=
    exists_preparedWindowRoomSheetPlanForClasses_using X anchors room B scheme exponent fine centred low mid deep
      M1 less ρ0 seams (fun {_ _ _ _ _ _} reference smaller enough =>
        ⟨reference.1.smallerReserve smaller enough, reference.2.smallerReserve smaller enough⟩)
      held rootSchedule.withFringes readSchedule.withFringes src tagged
  refine ⟨cap, cap0, reserve, reserve0, V, jets, opened, germ, fun β {ceiling} ceiling0 capped => ?_⟩
  obtain ⟨side, join, joins, sheets⟩ := read β ceiling0 capped
  refine ⟨side, join, joins, fun {R ι} A {nonnegative} prepared back weight angles jet taylor tuned control powers fringe => ?_⟩
  exact sheets A ⟨prepared, fringe⟩ back weight angles jet taylor tuned control powers

/-- The terminal seam radius can be selected with the limiting square. -/
theorem exists_preparedWindowRoomSheetPlanForClasses {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J : ℕ} {power : ℝ}
    {Y : CentreScheme F n q}
    (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power) (fine : J + 3 ≤ Y.broad)
    (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N) (deep : Y.broad < N)
    {M : ℕ} (M1 : 1 ≤ M) {weight₀ power₀ outer : ℝ} (less : outer < power)
    (held : Finset (Fin m))
    (rootSchedule : PreparedWindowBranchRoomSchedule X room B old J power weight₀ power₀ outer N held)
    (readSchedule : PreparedWindowBranchRoomSchedule X room B old J power 0 4 3 (M + 1) held)
    (src : Set (Space (n + k))) {tag : Tag}
    (tagged : ∀ y ∈ src, W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag) :
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (reserve : ℝ), 0 ≤ reserve ∧
      ∃ (V : Set (Space n)) (jets : ℕ) (ρ : ℝ), IsOpen V ∧ b ∈ V ∧ 0 < ρ ∧
        ∀ (β : ℝ) {ceiling : Fin m → ℝ}, (ceiling0 : ∀ j, 0 < ceiling j) → (∀ j, 4 * ceiling j ≤ cap j) →
          ∃ (side : ℝ) (join : Fin m → ℝ),
            (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧
            ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
              (P : PreparedBeforeData A reserve nonnegative),
              R.backstep ≤ β → side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
              jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
              Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
              (∀ i, (A.test i).geometry.sidePower ≤ outer) → P.RetainsFringe →
              ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
                RoomFamilySheets S src W.chart room B Y old tag V A weight₀ power₀ N broad M ρ broadRadius C p 0 := by
  obtain ⟨ρ, ρ0, seams⟩ := exists_limitSeam_uniform P
  obtain ⟨cap, cap0, reserve, reserve0, V, jets, opened, germ, read⟩ :=
    exists_preparedWindowRoomSheetPlanForClasses_atRadius X anchors room B scheme exponent fine centred low mid deep
      M1 less ρ0 seams held rootSchedule readSchedule src tagged
  exact ⟨cap, cap0, reserve, reserve0, V, jets, ρ, opened, germ, ρ0, @read⟩

#print axioms exists_preparedWindowRoomSheetPlanForClasses_using
#print axioms exists_preparedWindowRoomSheetPlanForClasses_atRadius
#print axioms exists_preparedWindowRoomSheetPlanForClasses

end Hilbert16.CleanRoom
