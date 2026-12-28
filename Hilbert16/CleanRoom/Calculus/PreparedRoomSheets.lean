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
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.BranchPointReads
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.BranchTubes
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FiberTube
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FreeColumnAllOrders
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.ExponentialMonomial.SeriesTail
/-! # Recorded sheets from reads at the working cut
Source: `04-calculus.tex:825–939,948–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The two equation reads on the chosen family's full range give recorded
sheets, derivative bounds and seams on that same range. -/
theorem exists_roomFamilySheets_atCut {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J : ℕ} {Y : CentreScheme F n q}
    (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power) (fine : J + 3 ≤ Y.broad)
    (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N) (deep : Y.broad < N)
    {M : ℕ} (M1 : 1 ≤ M) {weight₀ power₀ outer : ℝ} (src : Set (Space (n + k))) {tag : Tag}
    (tagged : ∀ y ∈ src, W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag)
    {rRoot ηRoot : ℝ} (rRoot0 : 0 < rRoot) (ηRoot0 : 0 < ηRoot) (margin : SquareMarginAt P rRoot ηRoot)
    {rRead ηRead : ℝ} (rRead0 : 0 < rRead) (ηRead0 : 0 < ηRead)
    (square : (CoreSquare.ofSystem S).SquareReadsWithin rRead ηRead)
    {ρ : ℝ} (seams : LimitSeamsWithin P ρ) {VRoot VRead VBranch VPosition : Set (Space n)} {branchJets positionJets : ℕ}
    (branch : X.square.BranchTestJetsIn room B (max N (Y.order + 1)) VBranch branchJets (min 1 (rRoot / 4)))
    (position : BranchPositionIn X room B J (min rRead ρ) VPosition positionJets)
    {QRoot QRead : PacketRequest m (n + q) k (Fin.append b u)}
    (rootWords : ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → word ∈ QRoot.derivatives)
    (readWords : ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ M + 1 → word ∈ QRead.derivatives)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (weight : weight₀ ≤ R.minimumSideWeight) (powers : ∀ i, (A.test i).geometry.sidePower ≤ outer)
    (tuned : ∀ i, TunedFreeRules (A.test i).path) (control : Nonempty (OrdinaryTaylorControl A R.taylorOrder))
    (jets : max (max branchJets positionJets) (max 2 (max N (Y.order + 1))) ≤ R.jetOrder)
    (taylor : max (max branchJets positionJets) (max 2 (max N (Y.order + 1))) ≤ R.taylorOrder)
    (rootReads : BranchPointReads X room B old QRoot J weight₀ power₀ outer VRoot 0 A)
    (sheetReads : BranchPointReads X room B old QRead J 0 4 3 VRead 0 A) :
    let V := ((VRoot ∩ (VBranch ∩ ball b (rRoot / 4))) ∩ Y.room) ∩ (VRead ∩ VPosition)
    ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
      RoomFamilySheets S src W.chart room B Y old tag V A weight₀ power₀ N broad M ρ broadRadius C p 0 := by
  have orders {d : ℕ} (h : max (max branchJets positionJets) (max 2 (max N (Y.order + 1))) ≤ d) :
      branchJets ≤ d ∧ positionJets ≤ d ∧ 2 ≤ d ∧ max N (Y.order + 1) ≤ d := by
    have small := max_le_iff.mp ((le_max_left _ _).trans h)
    have large := max_le_iff.mp ((le_max_right _ _).trans h)
    exact ⟨small.1, small.2, large.1, large.2⟩
  have tubes := exists_branchTubesForFamily X room B (low.trans mid.le) (le_max_left _ _) one_pos rRoot0 ηRoot0
    margin rootWords branch A (orders jets).1 (orders taylor).1 (orders jets).2.2.2 (orders taylor).2.2.2 tuned rootReads
  have roots := exists_testRootsForFamily X anchors room B scheme exponent fine centred low mid deep A (orders jets).2.2.1
    ((le_max_right _ _).trans (orders jets).2.2.2) ((le_max_right _ _).trans (orders taylor).2.2.2)
    tuned control tubes
  have reads := exists_sheetReadsForFamily X room B M1 rRead0 ηRead0 square seams readWords position
    A (orders jets).2.1 (orders taylor).2.1 tuned sheetReads
  simpa only [max_self] using exists_roomFamilySheetsForFamily X room B scheme low mid src tagged A weight powers tuned roots reads

/-- Fix the real room, jet budget and seam radius for two point readers.
These choices use their real neighbourhoods and the square, so the two
old requests can choose their backsteps and angles afterwards. -/
theorem exists_roomFamilySheets_readingRoom_atRadius {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J : ℕ} {Y : CentreScheme F n q}
    (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power) (fine : J + 3 ≤ Y.broad)
    (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N) (deep : Y.broad < N)
    {M : ℕ} (M1 : 1 ≤ M) {weight₀ power₀ outer : ℝ} (src : Set (Space (n + k))) {tag : Tag}
    (tagged : ∀ y ∈ src, W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag)
    {ρ : ℝ} (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ)
    {VRoot VRead : Set (Space n)}
    (openRoot : IsOpen VRoot) (inRoot : b ∈ VRoot) (openRead : IsOpen VRead) (inRead : b ∈ VRead) :
    ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
      ∀ {QRoot QRead : PacketRequest m (n + q) k (Fin.append b u)},
        (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → word ∈ QRoot.derivatives) →
        (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ M + 1 → word ∈ QRead.derivatives) →
        ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
          weight₀ ≤ R.minimumSideWeight → (∀ i, (A.test i).geometry.sidePower ≤ outer) →
          (∀ i, TunedFreeRules (A.test i).path) → Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
          jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
          BranchPointReads X room B old QRoot J weight₀ power₀ outer VRoot 0 A →
          BranchPointReads X room B old QRead J 0 4 3 VRead 0 A →
          ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
            RoomFamilySheets S src W.chart room B Y old tag V A weight₀ power₀ N broad M ρ broadRadius C p 0 := by
  obtain ⟨rRoot, ηRoot, rRoot0, ηRoot0, margin⟩ := squareMargin P
  obtain ⟨rRead, ηRead, rRead0, ηRead0, square⟩ := (CoreSquare.ofSystem S).squareRead_uniform
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  obtain ⟨VBranch, jetB, openBranch, inBranch, branch⟩ :=
    X.square.branchTestJets X.reads anchors X.level_nonneg region room B (max N (Y.order + 1))
      (lt_min one_pos (by positivity) : (0 : ℝ) < min 1 (rRoot / 4))
  obtain ⟨VPosition, jetP, openPosition, inPosition, position⟩ :=
    exists_branchPosition X anchors room B J (lt_min rRead0 ρ0)
  let V := ((VRoot ∩ (VBranch ∩ ball b (rRoot / 4))) ∩ Y.room) ∩ (VRead ∩ VPosition)
  let jets := max (max jetB jetP) (max 2 (max N (Y.order + 1)))
  refine ⟨V, jets, ((openRoot.inter (openBranch.inter isOpen_ball)).inter scheme.room_open).inter
    (openRead.inter openPosition),
    ⟨⟨⟨inRoot, inBranch, mem_ball_self (by positivity)⟩, scheme.room_contains⟩, inRead, inPosition⟩, ?_⟩
  intro QRoot QRead rootWords readWords R ι A weight powers tuned control jet taylor atRoots atSheets
  exact exists_roomFamilySheets_atCut X anchors room B scheme exponent fine centred low mid deep M1 src tagged
    rRoot0 ηRoot0 margin rRead0 ηRead0 square seams branch position rootWords readWords A weight powers
    tuned control jet taylor atRoots atSheets

/-- The terminal seam radius can be selected with the limiting square. -/
theorem exists_roomFamilySheets_readingRoom {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J : ℕ} {Y : CentreScheme F n q}
    (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power) (fine : J + 3 ≤ Y.broad)
    (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N) (deep : Y.broad < N)
    {M : ℕ} (M1 : 1 ≤ M) {weight₀ power₀ outer : ℝ} (src : Set (Space (n + k))) {tag : Tag}
    (tagged : ∀ y ∈ src, W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag)
    {VRoot VRead : Set (Space n)}
    (openRoot : IsOpen VRoot) (inRoot : b ∈ VRoot) (openRead : IsOpen VRead) (inRead : b ∈ VRead) :
    ∃ (V : Set (Space n)) (jets : ℕ) (ρ : ℝ), IsOpen V ∧ b ∈ V ∧ 0 < ρ ∧
      ∀ {QRoot QRead : PacketRequest m (n + q) k (Fin.append b u)},
        (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → word ∈ QRoot.derivatives) →
        (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ M + 1 → word ∈ QRead.derivatives) →
        ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
          weight₀ ≤ R.minimumSideWeight → (∀ i, (A.test i).geometry.sidePower ≤ outer) →
          (∀ i, TunedFreeRules (A.test i).path) → Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
          jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
          BranchPointReads X room B old QRoot J weight₀ power₀ outer VRoot 0 A →
          BranchPointReads X room B old QRead J 0 4 3 VRead 0 A →
          ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
            RoomFamilySheets S src W.chart room B Y old tag V A weight₀ power₀ N broad M ρ broadRadius C p 0 := by
  obtain ⟨ρ, ρ0, seams⟩ := exists_limitSeam_uniform P
  obtain ⟨V, jets, opened, germ, read⟩ :=
    exists_roomFamilySheets_readingRoom_atRadius X anchors room B scheme exponent fine centred low mid deep M1
      src tagged ρ0 seams openRoot inRoot openRead inRead
  exact ⟨V, jets, ρ, opened, germ, ρ0, @read⟩

#print axioms exists_roomFamilySheets_atCut
#print axioms exists_roomFamilySheets_readingRoom_atRadius
#print axioms exists_roomFamilySheets_readingRoom

end Hilbert16.CleanRoom
