import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.MemberColumnDemands
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PreparedMemberColumnData
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SelectedColumnAnswer
import Hilbert16.CleanRoom.Calculus.SelectedMemberColumnData
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswerCofinalColumns
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCofinalColumns
import Hilbert16.CleanRoom.Calculus.SolvedColumnDetuning
import Hilbert16.CleanRoom.Calculus.SolvedColumnMarks
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedPreparedColumns
import Hilbert16.CleanRoom.Calculus.SolvedReferenceColumns
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OwningSymbols.ColumnPoints
/-! # The prepared safe-column read in the solved list reply

The cofinal old columns and the good windows of a solved reply use
one detuning of the same old answer. The prepared read applies at
that detuning to both requests for column estimates.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,1077–1087`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OwningSymbols
open SheetService (memberAtlas memberClean)
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open scoped ContDiff

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R₀ : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R₀.problem} {G : LiftedImplicitGraph S R₀ B}
  {V : ServedChart S.context} {Co : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context Co}
  {old : Fin v → FrameAtom Co} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict cut) old g) {a : law.Answer}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {e : Fin v} {clean : Bool} {t : Finset (OldItem m q)} {d : ℕ} {c : ℝ}
  {branch : Space (n + k) → Space q} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift}

/-- The extra raw estimates used off the owning fringe of a safe column. -/
def SelectedSolvedSafeReadWithin
    (answer : SelectedColumnAnswer (V.restrict cut) old g) (branch : Space (n + k) → Space q) (δ width : ℝ) : Prop :=
    ∃ (H : RateThreshold m) (price : ℝ), CommonFar A H ∧ 0 < price ∧
      ∀ i (u : ℝ), (u ∈ graphSafeColumnTimes answer.good branch (letI := answer.good.finite; answer.good.sweeps.columnDetuning) A i ∨
        (A.test i).geometry.commonStart < u ∧ ForwardTarget A H i u ∧
        GoodWindows (A.test i) R.collarWindowConstant (Icc (u - width) (u + width))
          (packetRealSourcePath (A.test i)) ((fun o => {y | realOrdinaryGraphInput y (branch y) ∈ answer.good.sets δ o})) u) →
        ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow H z.re →
          ColumnPoint (A.test i) u sign j z → z ∉ ((A.test i).geometry.room sign j).fringe →
          (((A.test i).geometry.determination sign j).scale j z).re < (A.test i).path.enteringExceptional j →
          ∀ s, QuietReadAt (G := G) (memberAtlas (rootCore (old e).core) s) (memberClean clean s)
            (A.test i) (mark (A.test i).path.freeLog) t d c price sign j z

/-- The extra raw estimates used off the owning fringe of a safe column. -/
def SolvedSafeReadWithin (branch : Space (n + k) → Space q) (seedLift : ι → Bool → Fin m → G.Lift) (δ width : ℝ) : Prop :=
    ∃ (H : RateThreshold m) (price : ℝ), CommonFar A H ∧ 0 < price ∧
      ∀ i (u : ℝ), (u ∈ oldSafeTimes law branch (solvedColumnDetuning law a) a R A i ∨
        (A.test i).geometry.commonStart < u ∧ ForwardTarget A H i u ∧
        GoodWindows (A.test i) R.collarWindowConstant (Icc (u - width) (u + width))
          (packetRealSourcePath (A.test i)) (solvedGood law branch a δ (seedLift i)) u) →
        ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow H z.re →
          ColumnPoint (A.test i) u sign j z → z ∉ ((A.test i).geometry.room sign j).fringe →
          (((A.test i).geometry.determination sign j).scale j z).re < (A.test i).path.enteringExceptional j →
          ∀ s, QuietReadAt (G := G) (memberAtlas (rootCore (old e).core) s) (memberClean clean s)
            (A.test i) (mark (A.test i).path.freeLog) t d c price sign j z

/-- The extra raw estimates used off the owning fringe of a safe column. -/
def SolvedSafeRead (branch : Space (n + k) → Space q) (seedLift : ι → Bool → Fin m → G.Lift) (δ : ℝ) : Prop :=
  SolvedSafeReadWithin (G := G) (a := a) (A := A) (e := e) (clean := clean) (t := t) (d := d) (c := c) (mark := mark)
    law branch seedLift δ R.safeIntervalLength

/-- Read the required expensive points of the filled reply and the
cofinal old-safe set at a common detuning. -/
theorem exists_quiet_reads_at_selected_safe_timesWithin
    (answer : SelectedColumnAnswer (V.restrict cut) old g) {δ width : ℝ} (δ0 : 0 < δ)
    (prepared : ∀ ε : ℝ, 0 < ε → ∃ (H : RateThreshold m) (price : ℝ), CommonFar A H ∧ 0 < price ∧
      ∀ i u, u ∈ graphSafeColumnTimes answer.good branch ε A i →
        ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → H.Ready (A.test i).path z.re →
          ColumnPoint (A.test i) u sign j z → (((A.test i).geometry.determination sign j).scale j z).re <
            (A.test i).path.enteringExceptional j →
          ∀ s, QuietReadAt (G := G) (memberAtlas (rootCore (old e).core) s) (memberClean clean s)
            (A.test i) (mark (A.test i).path.freeLog) t d c price sign j z) :
    SelectedSolvedSafeReadWithin (G := G) (e := e) (clean := clean) (t := t) (d := d) (c := c) (mark := mark)
      (A := A) answer branch δ width := by
  letI := answer.good.finite
  let δ₀ := answer.good.sweeps.columnDetuning
  have old0 : 0 < δ₀ := answer.good.sweeps.columnDetuning_positive
  have mono {ε ε' : ℝ} (h : ε ≤ ε') : answer.good.sets ε' none ⊆ answer.good.sets ε none := by
    intro x hx c hc z
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (hx c hc z)
  obtain ⟨H, price, common, positive, quiet⟩ := prepared (min δ δ₀) (lt_min δ0 old0)
  refine ⟨H, price, common, positive, fun i u good sign j z below ready point _ cost => ?_⟩
  apply quiet i u _ sign j z below ready.2 point cost
  rcases good with safe | ⟨after, _, window⟩
  · exact ⟨safe.1, mono (min_le_right _ _) safe.2⟩
  · exact ⟨after, mono (min_le_left _ _) window.column⟩

/-- Read the required expensive points of the filled reply and the
cofinal old-safe set at a common detuning. -/
theorem exists_quiet_reads_at_solved_safe_timesWithin
    (seedLift : ι → Bool → Fin m → G.Lift) {δ width : ℝ} (δ0 : 0 < δ)
    (prepared : ∀ ε : ℝ, 0 < ε → ∃ (H : RateThreshold m) (price : ℝ), CommonFar A H ∧ 0 < price ∧
      ∀ i u, u ∈ oldSafeTimes law branch ε a R A i →
        ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → H.Ready (A.test i).path z.re →
          ColumnPoint (A.test i) u sign j z → (((A.test i).geometry.determination sign j).scale j z).re <
            (A.test i).path.enteringExceptional j →
          ∀ s, QuietReadAt (G := G) (memberAtlas (rootCore (old e).core) s) (memberClean clean s)
            (A.test i) (mark (A.test i).path.freeLog) t d c price sign j z) :
    SolvedSafeReadWithin (G := G) (e := e) (clean := clean) (t := t) (d := d) (c := c) (mark := mark)
      law (A := A) (a := a) branch seedLift δ width := by
  have old0 := solvedColumnDetuning_pos law a
  obtain ⟨H, price, common, positive, quiet⟩ := prepared (min δ (solvedColumnDetuning law a)) (lt_min δ0 old0)
  refine ⟨H, price, common, positive, fun i u good sign j z below ready point _ cost => ?_⟩
  apply quiet i u _ sign j z below ready.2 point cost
  rcases good with safe | ⟨after, _, window⟩
  · exact ⟨safe.1, good_column_mono_detuning law (min_le_right _ _) safe.2⟩
  · exact ⟨after, good_column_mono_detuning law (min_le_left _ _) window.column⟩

/-- Read the required expensive points of the filled reply and the
cofinal old-safe set at a common detuning. -/
theorem exists_quiet_reads_at_solved_safe_times
    (seedLift : ι → Bool → Fin m → G.Lift) {δ : ℝ} (δ0 : 0 < δ)
    (prepared : ∀ ε : ℝ, 0 < ε → ∃ (H : RateThreshold m) (price : ℝ), CommonFar A H ∧ 0 < price ∧
      ∀ i u, u ∈ oldSafeTimes law branch ε a R A i →
        ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → H.Ready (A.test i).path z.re →
          ColumnPoint (A.test i) u sign j z → (((A.test i).geometry.determination sign j).scale j z).re <
            (A.test i).path.enteringExceptional j →
          ∀ s, QuietReadAt (G := G) (memberAtlas (rootCore (old e).core) s) (memberClean clean s)
            (A.test i) (mark (A.test i).path.freeLog) t d c price sign j z) :
    SolvedSafeRead (G := G) (e := e) (clean := clean) (t := t) (d := d) (c := c) (mark := mark)
      law (A := A) (a := a) branch seedLift δ :=
  exists_quiet_reads_at_solved_safe_timesWithin law seedLift δ0 prepared

section PreparedSheet

variable {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
  {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Gx : SheetGraph Xw L weight} {ρ : ℝ}

/-- The same primary sheet consumed by the ordinary member estimates
pays its auxiliary safe-column reply. -/
theorem SelectedMemberColumnCase.replyWithin
    {answer : SelectedColumnAnswer (V.restrict cut) old g}
    {columnBranch : Space (n + k) → Space q}
    {Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
      columnBranch (limitJacobian P) ρ answer.working.controls A (d + 1)}
    (D : SelectedMemberColumnCase answer Gx Y) (anchors : PacketRegimeWitness C₀)
    (on : answer.servesAll) (erased : ∀ φ sign j, Gx.graph.erase (pathMark Gx.old S.context.firstBand φ sign j) = V.mark φ sign j)
    (equation : Fin q → Fin v) (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    {ctx : Fin v} (contextRoom : ProductRoom S.context) (context : (old ctx).core = contextRoom.core)
    (request : MemberColumnDemands (S := S) old answer.working g e ctx equation clean t d)
    {Hs Hp : RateThreshold m} (commonSheet : CommonFar A Hs) (commonPrior : CommonFar A Hp)
    (marked : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      Hs.Ready (A.test i).path z.re → Nonempty (MarkedColumnSheet Y i sign j z))
    {K p' : ℝ} (K0 : 0 ≤ K)
    (prior : ∀ s, BandsRead (G := Gx.graph) (memberAtlas (rootCore (old e).core) s) (memberClean clean s) A
      (fun i => pathMark Gx.old S.context.firstBand (A.test i).path.freeLog) t d Hp c K (bandSize A K) (bandMass A K p'))
    {δ width : ℝ} (δ0 : 0 < δ) :
    SelectedSolvedSafeReadWithin (G := Gx.graph) (e := e) (clean := clean) (t := t) (d := d) (c := c)
      (mark := fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j) (A := A) answer columnBranch δ width := by
  refine exists_quiet_reads_at_selected_safe_timesWithin answer δ0 (fun ε ε0 => ?_)
  obtain ⟨H, price, common, positive, quiet⟩ := Gx.exists_quiet_columns_of_selected_answer answer on anchors D.branch D.σ
    D.family D.fit Y erased D.sheets D.rootOrder D.rootBound0 ⟨Hs, commonSheet, marked⟩ D.branchJet D.branchTaylorOrder
    D.donor D.restriction D.literal D.angular (LeftSlack.blockShape_of_saturated anchors.flag_saturated) D.service D.sideWeight
    D.joins D.jet D.taylor D.span0 D.step0 D.stepLead D.reserveFits D.spanFits D.less D.powers D.opened D.ordinary
    D.serviceRoom D.oldRoom D.sweepRoom D.radius0 D.ballFit D.orders D.common D.readRoom D.common
    D.curveBound0 D.curve D.columnData equation atlas contextRoom context request commonPrior K0 prior ε0 D.windowConstant
  exact ⟨H, price, common, positive, fun i u safe => quiet i u safe.1 safe.2⟩

/-- The same primary sheet consumed by the ordinary member estimates
pays its auxiliary safe-column reply. -/
theorem PreparedMemberColumnCase.replyWithin
    {columnBranch : Space (n + k) → Space q}
    {Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
      columnBranch (limitJacobian P) ρ (law.working a).controls A (d + 1)}
    (D : PreparedMemberColumnCase law Gx Y) (anchors : PacketRegimeWitness C₀)
    (on : law.On a univ) (erased : ∀ φ sign j, Gx.graph.erase (pathMark Gx.old S.context.firstBand φ sign j) = V.mark φ sign j)
    (equation : Fin q → Fin v) (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    {ctx : Fin v} (contextRoom : ProductRoom S.context) (context : (old ctx).core = contextRoom.core)
    (request : MemberColumnDemands (S := S) old (law.working a) g e ctx equation clean t d)
    {Hs Hp : RateThreshold m} (commonSheet : CommonFar A Hs) (commonPrior : CommonFar A Hp)
    (marked : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      Hs.Ready (A.test i).path z.re → Nonempty (MarkedColumnSheet Y i sign j z))
    {K p' : ℝ} (K0 : 0 ≤ K)
    (prior : ∀ s, BandsRead (G := Gx.graph) (memberAtlas (rootCore (old e).core) s) (memberClean clean s) A
      (fun i => pathMark Gx.old S.context.firstBand (A.test i).path.freeLog) t d Hp c K (bandSize A K) (bandMass A K p'))
    (seedLift : ι → Bool → Fin m → Gx.graph.Lift) {δ width : ℝ} (δ0 : 0 < δ) :
    SolvedSafeReadWithin (G := Gx.graph) (e := e) (clean := clean) (t := t) (d := d) (c := c)
      (mark := fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j) law (A := A) (a := a) columnBranch seedLift δ width := by
  refine exists_quiet_reads_at_solved_safe_timesWithin law seedLift δ0 (fun ε ε0 => ?_)
  obtain ⟨H, price, common, positive, quiet⟩ := Gx.exists_prepared_quiet_columns_atTrialPower law on anchors D.branch D.σ
    D.family D.fit Y erased D.sheets D.rootOrder D.rootBound0 ⟨Hs, commonSheet, marked⟩ D.branchJet D.branchTaylorOrder
    D.donor D.restriction D.literal D.angular (LeftSlack.blockShape_of_saturated anchors.flag_saturated) D.service D.sideWeight
    D.joins D.jet D.taylor D.span0 D.step0 D.stepLead D.reserveFits D.spanFits D.less D.powers D.opened D.ordinary
    D.serviceRoom D.oldRoom D.sweepRoom D.radius0 D.ballFit D.orders D.common D.readRoom D.common
    D.curveBound0 D.curve D.columnData equation atlas contextRoom context request commonPrior K0 prior ε0 D.windowConstant
  exact ⟨H, price, common, positive, fun i u safe => quiet i u safe.1 safe.2⟩

/-- The same primary sheet consumed by the ordinary member estimates
pays its auxiliary safe-column reply. -/
theorem PreparedMemberColumnCase.reply
    {columnBranch : Space (n + k) → Space q}
    {Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
      columnBranch (limitJacobian P) ρ (law.working a).controls A (d + 1)}
    (D : PreparedMemberColumnCase law Gx Y) (anchors : PacketRegimeWitness C₀)
    (on : law.On a univ) (erased : ∀ φ sign j, Gx.graph.erase (pathMark Gx.old S.context.firstBand φ sign j) = V.mark φ sign j)
    (equation : Fin q → Fin v) (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    {ctx : Fin v} (contextRoom : ProductRoom S.context) (context : (old ctx).core = contextRoom.core)
    (request : MemberColumnDemands (S := S) old (law.working a) g e ctx equation clean t d)
    {Hs Hp : RateThreshold m} (commonSheet : CommonFar A Hs) (commonPrior : CommonFar A Hp)
    (marked : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      Hs.Ready (A.test i).path z.re → Nonempty (MarkedColumnSheet Y i sign j z))
    {K p' : ℝ} (K0 : 0 ≤ K)
    (prior : ∀ s, BandsRead (G := Gx.graph) (memberAtlas (rootCore (old e).core) s) (memberClean clean s) A
      (fun i => pathMark Gx.old S.context.firstBand (A.test i).path.freeLog) t d Hp c K (bandSize A K) (bandMass A K p'))
    (seedLift : ι → Bool → Fin m → Gx.graph.Lift) {δ : ℝ} (δ0 : 0 < δ) :
    SolvedSafeRead (G := Gx.graph) (e := e) (clean := clean) (t := t) (d := d) (c := c)
      (mark := fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j) law (A := A) (a := a) columnBranch seedLift δ :=
  PreparedMemberColumnCase.replyWithin law D anchors on erased equation atlas contextRoom context request commonSheet commonPrior marked K0 prior seedLift δ0

end PreparedSheet

#print axioms exists_quiet_reads_at_solved_safe_times
#print axioms SelectedMemberColumnCase.replyWithin
#print axioms PreparedMemberColumnCase.replyWithin
#print axioms PreparedMemberColumnCase.reply

end Hilbert16.CleanRoom.Series
