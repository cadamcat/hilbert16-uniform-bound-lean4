import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CappedOldAnswerClass
import Hilbert16.CleanRoom.Calculus.ColumnLaw
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FittedCentralWindowMemberPay
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedMemberReads
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SolvedAnswerCofinalColumns
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCofinalColumns
import Hilbert16.CleanRoom.Calculus.SolvedColumnDetuning
import Hilbert16.CleanRoom.Calculus.SolvedInitialFitted
import Hilbert16.CleanRoom.Calculus.SolvedListConstants
import Hilbert16.CleanRoom.Calculus.SolvedMemberAssembly
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedMemberPaysFor
import Hilbert16.CleanRoom.Calculus.SolvedReplies
import Hilbert16.CleanRoom.Calculus.SolvedReservedAnswer
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.Calculus.SolvedWideSlotColumns
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The initial plan of the solved scalars at a selected old class -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OrdinaryPacketPackages (ProductRoom)

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict frameCut) old g) (Gx : SheetGraph Xw L weight)
  {C' : PacketCore Gx.graph.Lift F n b} (X : SolvedMembers Gx.graph old C') (V' : ServedChart C')

local notation "Jacobian" => limitJacobian P
local notation "pathMarks" => fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j
local notation "SolvedMembersHere" => X.withOperandRoot true
local notation "safeAt" =>
  fun a c {_} A => oldSafeTimes law Gx.wide.value (solvedColumnDetuning law a) a c A

/-- The selected old chart and a paid reserve give the actual trial reads. -/
def FittedCentralTrialReads (ρ : ℝ) (equations : Fin q → Fin v) (ctx : Fin v)
    (markNames : V'.mark = pathMarks) (e : Fin v) (M : MemberSetting SolvedMembersHere e)
    (Wi : PacketRequest m n k b) (d B : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u))
    (cap : Fin m → ℝ) (reserve : ℝ) (jets : ℕ) (near : Set (ComplexSpace n)) : Prop :=
    ∀ a : law.Answer, model.SameBeforeCeiling ((law.working a).controls.withItems model) →
      (law.good a).sweeps.order ≤ B → (law.working a).controls.safeIntervalLength ≤ 1 →
      (∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ cap j) →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b,
      TrialControls Gx.graph near (law.working a).controls side jets c →
      c.backstep + 13 ≤ (law.working a).controls.backstep →
      c.collarWindowConstant ≤ (law.working a).controls.collarWindowConstant →
      ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
        SheetPreparedAdmission A reserve →
        ∃ Y : WindowSheetService Gx.graph V V'.mark Gx.wide.value Jacobian ρ (law.working a).controls A (d + 1),
          PreparedMemberReads (Y.withEqualMarks markNames) (X.clean e) e equations
            (M.need Jacobian equations ctx (M.paidSymbolSet Jacobian) (M.paidSymbolSet_free Jacobian)
              (M.paidSymbolSet_band Jacobian) Wi d)

/-- At the fixed numerical class of a member, the chosen room, jet order
and reserve pay its prepared old reads. -/
def FittedCentralPreparationAt (ρ : ℝ) (equations : Fin q → Fin v) (ctx : Fin v)
    (markNames : V'.mark = pathMarks) (e : Fin v) (M : MemberSetting SolvedMembersHere e)
    (Wi : PacketRequest m n k b) (d B : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u))
    (cap : Fin m → ℝ) (reserve : ℝ) (jets : ℕ) (near : Set (ComplexSpace n)) : Prop :=
  13 ≤ reserve ∧ IsOpen near ∧ Blueprint.complexify b ∈ near ∧
    (∀ t ∈ near, t ∈ Gx.graph.ordinary.complexDomain →
      Gx.graph.ordinary.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) ∧
    FittedCentralTrialReads law Gx X V' ρ equations ctx markNames e M Wi d B model cap reserve jets near

/-- At one old working class, fix geometry before choosing the paired
admission and the aggregate reserve. -/
def FittedCentralPreparationBeforeReserves (ρ : ℝ) (equations : Fin q → Fin v) (ctx : Fin v)
    (markNames : V'.mark = pathMarks) (e : Fin v) (M : MemberSetting SolvedMembersHere e)
    (Wi : PacketRequest m n k b) (d B : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u))
    (cap : Fin m → ℝ) (jets : ℕ) (near : Set (ComplexSpace n)) : Prop :=
  IsOpen near ∧ Blueprint.complexify b ∈ near ∧
    (∀ t ∈ near, t ∈ Gx.graph.ordinary.complexDomain →
      Gx.graph.ordinary.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) ∧
    ∀ pairedReserve : ℝ, 0 ≤ pairedReserve → ∃ reserve : ℝ, 13 ≤ reserve ∧
      FittedCentralTrialReads law Gx X V' ρ equations ctx markNames e M Wi d B model cap reserve jets near

/-- The selected old chart prepares the scalar and equation reads
for a finite member demand. -/
def FittedCentralPreparations (ρ : ℝ) (equations : Fin q → Fin v) (ctx : Fin v)
    (markNames : V'.mark = pathMarks) : Prop :=
  ∀ (e : Fin v) (M : MemberSetting SolvedMembersHere e) (Wi : PacketRequest m n k b) (d B : ℕ)
  (model : PacketRequest m (n + q) k (Fin.append b u)),
  ∃ (cap : Fin m → ℝ) (reserve : ℝ) (jets : ℕ) (near : Set (ComplexSpace n)),
    (∀ j, 0 < cap j) ∧
    FittedCentralPreparationAt law Gx X V' ρ equations ctx markNames e M Wi d B model cap reserve jets near

/-- The ceiling of the fixed finite calculation is chosen before the
working class and the reserve of the selected old answer. -/
def FittedCentralPreparationsWithCommonCap (ρ : ℝ) (equations : Fin q → Fin v) (ctx : Fin v)
    (markNames : V'.mark = pathMarks) : Prop :=
  ∀ (e : Fin v) (M : MemberSetting SolvedMembersHere e) (Wi : PacketRequest m n k b) (d : ℕ),
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧
    ∀ B model, ∃ (jets : ℕ) (near : Set (ComplexSpace n)),
      FittedCentralPreparationBeforeReserves law Gx X V' ρ equations ctx markNames e M Wi d B model cap jets near

/-- A common ceiling supplies the preparation of each selected class. -/
theorem FittedCentralPreparationsWithCommonCap.atWorkingClass
    {ρ : ℝ} {equations : Fin q → Fin v} {ctx : Fin v} {markNames : V'.mark = pathMarks}
    (h : FittedCentralPreparationsWithCommonCap law Gx X V' ρ equations ctx markNames) :
    FittedCentralPreparations law Gx X V' ρ equations ctx markNames := by
  intro e M Wi d B model
  obtain ⟨cap, positive, atClass⟩ := h e M Wi d
  obtain ⟨jets, near, opened, germ, graphNear, chooseReserve⟩ := atClass B model
  obtain ⟨reserve, enough, read⟩ := chooseReserve 0 le_rfl
  exact ⟨cap, reserve, jets, near, positive, enough, opened, germ, graphNear, read⟩

/-- All members choose their ceilings on the same indexing of old working
classes. An index can retain the complete class or be constant. -/
def FittedCentralPreparationsBy {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T)
    (ρ : ℝ) (equations : Fin q → Fin v) (ctx : Fin v) (markNames : V'.mark = pathMarks) : Prop :=
  ∀ (e : Fin v) (M : MemberSetting SolvedMembersHere e) (Wi : PacketRequest m n k b) (d : ℕ),
    ∃ cap : T → Fin m → ℝ, (∀ t j, 0 < cap t j) ∧
    ∀ B model, ∃ (jets : ℕ) (near : Set (ComplexSpace n)),
      FittedCentralPreparationBeforeReserves law Gx X V' ρ equations ctx markNames e M Wi d B model (cap (key B model)) jets near

/-- The selected old answer pays the finite working demands of one part of
the solved list. The near room, angle bound and jet orders belong to the
working class. -/
def FittedCentralWorkingConstruction (g' : Fin v → PacketRequest m n k b → ℝ)
    (kept : KeptItems m v) (lists : Fin v → ItemDomainLists m n b) (part : Set (Fin v)) : Prop :=
  ∀ items : Fin v → PacketRequest m n k b,
  ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
    (∀ x, kept.Holds items part x (need x)) ∧
    ∀ (bound : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)),
      ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (cap : Fin m → ℝ) (reserve : ℝ),
        IsOpen near ∧ Blueprint.complexify b ∈ near ∧ (∀ j, 0 < cap j) ∧ 13 ≤ reserve ∧
        ∀ a₀ : law.Answer, law.On a₀ univ → Contains (law.working a₀) need univ level powers →
          (law.working a₀).controls.jetOrder ≤ bound → (law.working a₀).controls.taylorOrder ≤ bound →
          model.SameBeforeCeiling ((law.working a₀).controls.withItems model) →
          (law.working a₀).controls.safeIntervalLength ≤ 1 →
          (∀ j, (law.working a₀).controls.maximumJoinEpsilon j ≤ cap j) →
          ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls Gx.graph near (law.working a₀).controls side jets c →
            c.backstep + 13 ≤ (law.working a₀).controls.backstep →
            ∀ (_ : ∀ e ∈ part, ClosedItems ((SolvedMembersHere).atom lists e).core (items e))
              (_ : ∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger →
                t ∈ ((SolvedMembersHere).atom lists e).core.ordinaryDomain)
              (_ : ∀ e ∈ part, OrdinaryRoomFits ((SolvedMembersHere).atom lists e).core (PacketRequest.empty c.ordinary)
                { c.withItems (items e) with ordinaryDomainRequirements := [] })
              (_ : ∀ e ∈ part, RoomInRequirements (c.withItems (items e))) (_ : law.On a₀ univ)
              (_ : (law.working a₀).controls.retainedJoins = c.retainedJoins)
              (_ : ∀ x I, kept.Asked items part x I → I.In ((law.working a₀).items x)),
            ∃ a : SolvedReservedAnswer law (SolvedMembersHere).atom V' g' lists near kept,
              a.old = a₀ ∧ a.working = ⟨c, items⟩ ∧ a.part = part ∧ a.reserve = reserve

/-- The working-class key selects the ceiling before any numerical answer. -/
def FittedCentralWorkingConstructionBy {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T) (g' : Fin v → PacketRequest m n k b → ℝ)
    (kept : KeptItems m v) (lists : Fin v → ItemDomainLists m n b) (part : Set (Fin v)) : Prop :=
  ∀ items : Fin v → PacketRequest m n k b,
  ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ) (cap : T → Fin m → ℝ),
    (∀ x, kept.Holds items part x (need x)) ∧ (∀ t j, 0 < cap t j) ∧
    ∀ (bound : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)),
      ∃ (near : Set (ComplexSpace n)) (jets : ℕ),
        IsOpen near ∧ Blueprint.complexify b ∈ near ∧
        ∀ pairedReserve : ℝ, 0 ≤ pairedReserve → ∃ reserve : ℝ, 13 ≤ reserve ∧
          ∀ a₀ : law.Answer, law.On a₀ univ → Contains (law.working a₀) need univ level powers →
            (law.working a₀).controls.jetOrder ≤ bound → (law.working a₀).controls.taylorOrder ≤ bound →
            model.SameBeforeCeiling ((law.working a₀).controls.withItems model) →
            (law.working a₀).controls.safeIntervalLength ≤ 1 →
            (∀ j, (law.working a₀).controls.maximumJoinEpsilon j ≤ cap (key bound model) j) →
            ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls Gx.graph near (law.working a₀).controls side jets c →
              c.backstep + 13 ≤ (law.working a₀).controls.backstep →
              ∀ (_ : ∀ e ∈ part, ClosedItems ((SolvedMembersHere).atom lists e).core (items e))
                (_ : ∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger →
                  t ∈ ((SolvedMembersHere).atom lists e).core.ordinaryDomain)
                (_ : ∀ e ∈ part, OrdinaryRoomFits ((SolvedMembersHere).atom lists e).core (PacketRequest.empty c.ordinary)
                  { c.withItems (items e) with ordinaryDomainRequirements := [] })
                (_ : ∀ e ∈ part, RoomInRequirements (c.withItems (items e))) (_ : law.On a₀ univ)
                (_ : (law.working a₀).controls.retainedJoins = c.retainedJoins)
                (_ : ∀ x I, kept.Asked items part x I → I.In ((law.working a₀).items x)),
              ∃ a : SolvedReservedAnswer law (SolvedMembersHere).atom V' g' lists near kept,
                a.old = a₀ ∧ a.working = ⟨c, items⟩ ∧ a.part = part ∧ a.reserve = reserve

/-- The ceiling chosen before the numerical controls serves each working
class of the same selected core. -/
theorem FittedCentralWorkingConstructionBy.atWorkingClass {T : Type}
    {key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T}
    {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    {lists : Fin v → ItemDomainLists m n b} {part : Set (Fin v)}
    (h : FittedCentralWorkingConstructionBy law Gx X V' key g' kept lists part) :
    FittedCentralWorkingConstruction law Gx X V' g' kept lists part := by
  intro items
  obtain ⟨need, level, powers, cap, holds, positive, prepare⟩ := h items
  refine ⟨need, level, powers, holds, fun B model => ?_⟩
  obtain ⟨near, jets, opened, germ, chooseReserve⟩ := prepare B model
  obtain ⟨reserve, enough, select⟩ := chooseReserve 0 le_rfl
  exact ⟨near, jets, cap (key B model), reserve, opened, germ, positive _, enough, select⟩

/-- At fixed finite words and a selected old working class, the
selected fitted central-root members determine one reply with its own local
canonical cuts and a common reserve before numerical selection.
Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:34–77,101–127,223–241,943–1105`.
-/
theorem exists_fittedCentralWorkingBuilder_by_class {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T) (short : law.ShortWindows)
    (ρ : ℝ) (anchors : PacketRegimeWitness C₀)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (equations : Fin q → Fin v) (ctx : Fin v)
    (atlasE : ∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    (oldMark : Gx.old = V.mark) (markNames : V'.mark = pathMarks)
    (background : ∀ sign (j : Fin m), C'.background sign j j =
      (Gx.graph.atDepth sign j.castSucc).pullback Gx.graph.erase (S.context.background sign j j))
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (one : Xw.square.OneRoomReads)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    (prepares : FittedCentralPreparationsBy law Gx X V' key ρ equations ctx markNames)
    (lists : KeptItems m v → Fin v → ItemDomainLists m n b)
    (backgroundFits : ∀ (kept : KeptItems m v) (e : Fin v) (c Wi : PacketRequest m n k b),
      OrdinaryRoomFits ((SolvedMembersHere).atom (lists kept) e).core (PacketRequest.empty c.ordinary)
        { c.withItems Wi with ordinaryDomainRequirements := [] } →
      BackgroundRoomFits ((SolvedMembersHere).atom (lists kept) e).core (PacketRequest.empty c.ordinary) (c.withItems Wi)) :
    ∃ (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v),
      (∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q') ∧
      ∀ (part : Set (Fin v)), part.Nonempty →
        FittedCentralWorkingConstructionBy law Gx X V' key g' kept (lists kept) part := by
  classical
  obtain ⟨M, η, η0, regular⟩ := exists_solved_settings frameCut SolvedMembersHere
  have erased (φ sign j) : Gx.graph.erase (V'.mark φ sign j) = V.mark φ sign j := by
    rw [markNames]
    change Gx.old φ sign j = V.mark φ sign j
    rw [oldMark]
  have domain : V'.chart.realDomain ⊆ Gx.wideChartCore.realDomain :=
    fun _ h => Gx.wideSheetRoom.wide (slot.room h)
  let g' (e : Fin v) := (M e).solvedPrice equations ctx g
  let K (e : Fin v) := (M e).solvedKept equations ctx
  let kept := KeptItems.ofMembers K
  refine ⟨g', kept, fun e _ _ same => (M e).solvedPrice_sameShape equations ctx g same, fun part nonempty items => ?_⟩
  choose need level powers depth holds pay using fun e => (M e).memberFittedPlanCentral (A₀ := law) (V' := V') (g' := g') equations ctx ρ
    (fun c => c.safeIntervalLength / 3) anchors gShape (fun _ => rfl) recordedGraph_rules erased markNames background domain
    firstMarks atlasE Dc ctxCore η0 (regular e) ρ0 limitMargin items
  let members := (List.finRange v).filter (fun e => decide (e ∈ part))
  have inMembers (e : Fin v) : e ∈ members ↔ e ∈ part := by
    simp [members]
  let active := Finset.univ.filter (fun e => e ∈ part)
  have inActive (e : Fin v) : e ∈ active ↔ e ∈ part := by simp [active]
  have activeNonempty : active.Nonempty := by
    obtain ⟨e, he⟩ := nonempty
    exact ⟨e, (inActive e).mpr he⟩
  let base : OrdinaryRoom (n + q) (Fin.append b u) := concentricRoom (Fin.append b u) one_pos
  let jointNeed : Fin v → PacketRequest m (n + q) k (Fin.append b u) := fun x =>
    members.foldr (fun e acc => joinDemands (need e x) acc) (PacketRequest.empty base)
  let jointLevel := members.foldr (fun e acc => max (level e) acc) 0
  let jointPowers := members.flatMap powers
  choose cap cap0 atClass using fun e => prepares e (M e) (items e) (depth e)
  let classCap (t : T) (j : Fin m) := active.inf' activeNonempty (fun e => cap e t j)
  refine ⟨jointNeed, jointLevel, jointPowers, classCap,
    fun x => holds_foldr_join K items part x (fun e => need e x) (fun e => holds e x) base members (fun e he => (inMembers e).mp he),
    fun t j => (Finset.lt_inf'_iff activeNonempty).mpr fun e _ => cap0 e t j, fun bound model => ?_⟩
  choose jets near opened germ graphNear chooseReserve using fun e => atClass e bound model
  have modelGerm : Blueprint.complexify (Fin.append b u) ∈ model.ordinary.larger :=
    model.ordinary.closure_inside (subset_closure model.ordinary.contains_germ)
  obtain ⟨sweepRoom, sweepJets, sweepOpen, sweepGerm, sweepsAt⟩ :=
    solvedSweeps_of_wideSlot_in Gx one law V' slot model.ordinary.larger_open modelGerm bound
  let classNear := sweepRoom ∩ ⋂ e, near e
  let classJets := max (m + 3) (max sweepJets (Finset.univ.sup fun e => max (jets e) (m + 6)))
  have capLe (e : Fin v) (he : e ∈ part) (j : Fin m) : classCap (key bound model) j ≤ cap e (key bound model) j := Finset.inf'_le _ ((inActive e).mpr he)
  have jetsLe (e : Fin v) : max (jets e) (m + 6) ≤ classJets := by
    have bound : max (jets e) (m + 6) ≤ Finset.univ.sup (fun i => max (jets i) (m + 6)) :=
      Finset.le_sup (f := fun i => max (jets i) (m + 6)) (Finset.mem_univ e)
    exact bound.trans ((le_max_right _ _).trans (le_max_right _ _))
  have sweepJetsLe : sweepJets ≤ classJets := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨classNear, classJets, sweepOpen.inter (isOpen_iInter_of_finite opened),
    ⟨sweepGerm, mem_iInter.mpr germ⟩, ?_⟩
  intro pairedReserve pairedReserve0
  choose reserve reserveEnough prepare using fun e => chooseReserve e pairedReserve pairedReserve0
  have reserve0 (e : Fin v) : 0 ≤ reserve e := by linarith [reserveEnough e]
  let classReserve := ∑ e ∈ active, reserve e
  have reserveLe (e : Fin v) (he : e ∈ part) : reserve e ≤ classReserve :=
    Finset.single_le_sum (f := reserve) (fun d _ => reserve0 d) ((inActive e).mpr he)
  have classReserveEnough : 13 ≤ classReserve := by
    obtain ⟨e, he⟩ := nonempty
    exact (reserveEnough e).trans (reserveLe e he)
  have classReserve0 : 0 ≤ classReserve := by linarith
  refine ⟨classReserve, classReserveEnough, ?_⟩
  intro a₀ on₀ contains orderJ orderT fitsClass oldSafe capped
  let W := (law.working a₀).controls
  have sweepOrder : (law.good a₀).sweeps.order ≤ bound := (short.orders a₀).1.trans orderJ
  have wide : model.ordinary.larger ⊆ (law.good a₀).sweeps.near :=
    fun z h => short.fits a₀ (subset_closure (fitsClass.ordinary.symm ▸ h))
  obtain ⟨sweeps, sweepNearEq, sweepJetsEq, value, owner, offset, period⟩ := sweepsAt a₀ wide sweepOrder
  choose sideTrial trial using fun e : part => prepare e.val a₀ fitsClass sweepOrder oldSafe
    (fun j => (capped j).trans (capLe e.val e.property j))
  have memberContains (e : Fin v) (he : e ∈ part) : Contains (law.working a₀) (need e) univ (level e) (powers e) := by
    have le : level e ≤ jointLevel := le_foldr_max level members e ((inMembers e).mpr he)
    exact ⟨fun x _ => (demandsIn_foldr_join (fun e => need e x) _ members e ((inMembers e).mpr he)).trans
        (contains.demands x (mem_univ x)),
      (Nat.cast_le.mpr le).trans contains.side, le.trans contains.jet, le.trans contains.taylor,
      fun p hp => contains.buffers p (List.mem_flatMap.mpr ⟨e, (inMembers e).mpr he, hp⟩)⟩
  let admissible (e : Fin v) (Wi : PacketRequest m n k b) (d B : ℕ) (a : law.Answer) (c : PacketRequest m n k b) : Prop :=
    Wi = items e ∧ d = depth e ∧ B = bound ∧ a = a₀ ∧
      c.backstep + 13 ≤ W.backstep ∧ c.collarWindowConstant ≤ W.collarWindowConstant
  have payAt (e : part) := pay e.val (fun _ _ _ _ => near e.val) (fun _ _ _ _ => jets e.val) (admissible e.val)
    (fun _ _ _ _ {_ _} A => SheetPreparedAdmission A (reserve e.val))
    (fun Wi d B a _ _ _ => ⟨sideTrial e, by
      intro c fit settled ι A angular carried admitted
      obtain ⟨rfl, rfl, rfl, rfl, clock, collar⟩ := settled
      exact trial e c fit clock collar ι A angular carried admitted⟩)
    (fun _ _ _ _ => graphNear e.val)
  choose side reply using fun e : part => payAt e bound a₀ on₀ (memberContains e.val e.property) orderJ orderT
  let _ : Fintype part := Fintype.ofFinite part
  let commonSide : ℝ := ∑ e, |side e|
  have sideLe (e : part) : side e ≤ commonSide := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun e => |side e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  refine ⟨commonSide, fun c follows clock closed ordinary fits roomIn onU joins asked => ⟨
    { old := a₀
      on := onU
      working := ⟨c, items⟩
      part := part
      closed := closed
      ordinary := ordinary
      fits := fits
      roomIn := roomIn
      side := commonSide
      jets := classJets
      follows := follows
      joins := joins
      asked := asked
      reserve := classReserve
      nonnegative := classReserve0
      sweeps := sweeps
      sweepRoom := by rw [sweepNearEq]; exact inter_subset_left
      sweepOrder := by rw [sweepJetsEq]; exact sweepJetsLe
      reply := ?_ }, rfl, rfl, rfl, rfl⟩⟩
  intro w index sub ι A angular carries admitted seed lifts δ hδ
  have columnNear : closure c.ordinary.larger ⊆ sweeps.near := by
    rw [sweepNearEq]
    exact follows.close.trans inter_subset_left
  have columnOrder : sweeps.order ≤ classJets := by rw [sweepJetsEq]; exact sweepJetsLe
  obtain ⟨H, common, cofinal⟩ := SolvedColumns.cofinal_of_sweeps law a₀ sweeps value offset period A carries columnNear
    (columnOrder.trans follows.jets_le) (columnOrder.trans follows.taylor_le) follows.safe
  have order : m + 3 ≤ c.taylorOrder := (le_max_left _ _).trans follows.taylor_le
  have oldReply : ListReplyWithin (⟨c, fun p => items (index p)⟩ : ListRequest m n k (w + 1) b) A
      (fun p => (SolvedMembersHere).atom (lists kept) (index p)) (fun p => (closed (index p) (sub (mem_range_self p))).cuts c)
      seed (fun p => g' (index p)) (solvedGood law Gx.wide.value a₀ δ) (c.safeIntervalLength / 3) := by
    refine listReplyWithin_of_memberReplies (W := ⟨c, fun p => items (index p)⟩)
      A _ _ seed _ _ angular order common cofinal (fun p => ?_)
    let e := index p
    let h : e ∈ part := sub (mem_range_self p)
    let ep : part := ⟨e, h⟩
    have adjusted : FollowsControls Gx.graph (near e) W (side ep) (max (jets e) (m + 6)) c :=
      { follows with
        side_le := (sideLe ep).trans follows.side_le
        jets_le := (jetsLe e).trans follows.jets_le
        taylor_le := (jetsLe e).trans follows.taylor_le
        close := fun _ h => mem_iInter.mp (follows.close h).2 e }
    refine reply ep c adjusted ⟨rfl, rfl, rfl, rfl, clock, follows.collar.le⟩
      (lists kept) index p rfl (fun p => closed (index p) (sub (mem_range_self p)))
      (fun p => ordinary (index p) (sub (mem_range_self p))) (fun p => fits (index p) (sub (mem_range_self p)))
      (fun p => backgroundFits kept _ c _ (fits (index p) (sub (mem_range_self p)))) ι A angular carries
      (admitted.smaller (reserve0 e) (reserveLe e h)) seed lifts (fun h => h.elim) δ hδ
  obtain ⟨J, read, cutoff, cuts, back, grows, far, numerical, ready, columns⟩ := oldReply
  exact ⟨J, read, cutoff, cuts, back, grows, far, numerical, ready, fun e i u past target win =>
    columns e i u past target (win.mono fun o => (solvedSweeps_sets law V' Gx.wide.value value owner offset period δ _ o).subset)⟩

/-- When the full working class selects the ceiling, the fitted builder
serves each class of the finite list. -/
theorem exists_fittedCentralWorkingBuilder (short : law.ShortWindows)
    (ρ : ℝ) (anchors : PacketRegimeWitness C₀)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (equations : Fin q → Fin v) (ctx : Fin v)
    (atlasE : ∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    (oldMark : Gx.old = V.mark) (markNames : V'.mark = pathMarks)
    (background : ∀ sign (j : Fin m), C'.background sign j j =
      (Gx.graph.atDepth sign j.castSucc).pullback Gx.graph.erase (S.context.background sign j j))
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (one : Xw.square.OneRoomReads)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    (prepares : FittedCentralPreparations law Gx X V' ρ equations ctx markNames)
    (lists : KeptItems m v → Fin v → ItemDomainLists m n b)
    (backgroundFits : ∀ (kept : KeptItems m v) (e : Fin v) (c Wi : PacketRequest m n k b),
      OrdinaryRoomFits ((SolvedMembersHere).atom (lists kept) e).core (PacketRequest.empty c.ordinary)
        { c.withItems Wi with ordinaryDomainRequirements := [] } →
      BackgroundRoomFits ((SolvedMembersHere).atom (lists kept) e).core (PacketRequest.empty c.ordinary) (c.withItems Wi)) :
    ∃ (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v),
      (∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q') ∧
      ∀ (part : Set (Fin v)), part.Nonempty →
        FittedCentralWorkingConstruction law Gx X V' g' kept (lists kept) part := by
  let key (B : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)) := (B, model)
  have prep : FittedCentralPreparationsBy law Gx X V' key ρ equations ctx markNames := by
    intro e M Wi d
    choose cap reserve jets near positive pay using fun p : ℕ × PacketRequest m (n + q) k (Fin.append b u) =>
      prepares e M Wi d p.1 p.2
    refine ⟨cap, positive, fun B model => ?_⟩
    obtain ⟨enough, opened, germ, graphNear, read⟩ := pay (B, model)
    exact ⟨jets (B, model), near (B, model), opened, germ, graphNear, fun _ _ => ⟨reserve (B, model), enough, read⟩⟩
  obtain ⟨g', kept, shape, build⟩ := exists_fittedCentralWorkingBuilder_by_class law Gx X V' key short ρ
    anchors gShape equations ctx atlasE Dc ctxCore oldMark markNames background slot one firstMarks ρ0 limitMargin
    prep lists backgroundFits
  exact ⟨g', kept, shape, fun part nonempty => FittedCentralWorkingConstructionBy.atWorkingClass law Gx X V'
    (build part nonempty)⟩

/-- The finite list keeps a single ceiling before the old working class
when all its actual members supply their ceilings in that order. -/
theorem exists_fittedCentralWorkingBuilderWithCommonCap (short : law.ShortWindows)
    (ρ : ℝ) (anchors : PacketRegimeWitness C₀)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (equations : Fin q → Fin v) (ctx : Fin v)
    (atlasE : ∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    (oldMark : Gx.old = V.mark) (markNames : V'.mark = pathMarks)
    (background : ∀ sign (j : Fin m), C'.background sign j j =
      (Gx.graph.atDepth sign j.castSucc).pullback Gx.graph.erase (S.context.background sign j j))
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (one : Xw.square.OneRoomReads)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    (prepares : FittedCentralPreparationsWithCommonCap law Gx X V' ρ equations ctx markNames)
    (lists : KeptItems m v → Fin v → ItemDomainLists m n b)
    (backgroundFits : ∀ (kept : KeptItems m v) (e : Fin v) (c Wi : PacketRequest m n k b),
      OrdinaryRoomFits ((SolvedMembersHere).atom (lists kept) e).core (PacketRequest.empty c.ordinary)
        { c.withItems Wi with ordinaryDomainRequirements := [] } →
      BackgroundRoomFits ((SolvedMembersHere).atom (lists kept) e).core (PacketRequest.empty c.ordinary) (c.withItems Wi)) :
    ∃ (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v),
      (∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q') ∧
      ∀ (part : Set (Fin v)), part.Nonempty →
        FittedCentralWorkingConstructionBy law Gx X V' (fun _ _ => ()) g' kept (lists kept) part := by
  have prep : FittedCentralPreparationsBy law Gx X V' (fun _ _ => ()) ρ equations ctx markNames := by
    intro e M Wi d
    obtain ⟨cap, positive, select⟩ := prepares e M Wi d
    exact ⟨fun _ => cap, fun _ => positive, select⟩
  exact exists_fittedCentralWorkingBuilder_by_class law Gx X V' (fun _ _ => ()) short ρ anchors gShape
    equations ctx atlasE Dc ctxCore oldMark markNames background slot one firstMarks ρ0 limitMargin prep lists backgroundFits

/-- Use the selected construction on the whole finite list. -/
theorem exists_fittedCentralInitialBuilder [NeZero v] (short : law.ShortWindows)
    (ρ : ℝ) (anchors : PacketRegimeWitness C₀)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (equations : Fin q → Fin v) (ctx : Fin v)
    (atlasE : ∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    (oldMark : Gx.old = V.mark) (markNames : V'.mark = pathMarks)
    (background : ∀ sign (j : Fin m), C'.background sign j j =
      (Gx.graph.atDepth sign j.castSucc).pullback Gx.graph.erase (S.context.background sign j j))
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (one : Xw.square.OneRoomReads)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    (prepares : FittedCentralPreparations law Gx X V' ρ equations ctx markNames)
    (lists : KeptItems m v → Fin v → ItemDomainLists m n b)
    (backgroundFits : ∀ (kept : KeptItems m v) (e : Fin v) (c Wi : PacketRequest m n k b),
      OrdinaryRoomFits ((SolvedMembersHere).atom (lists kept) e).core (PacketRequest.empty c.ordinary)
        { c.withItems Wi with ordinaryDomainRequirements := [] } →
      BackgroundRoomFits ((SolvedMembersHere).atom (lists kept) e).core (PacketRequest.empty c.ordinary) (c.withItems Wi)) :
    ∃ (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v),
      (∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q') ∧
      ∀ items : Fin v → PacketRequest m n k b,
        ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
          (∀ x, kept.Holds items univ x (need x)) ∧
          ∀ (bound : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)),
            ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (cap : Fin m → ℝ) (reserve : ℝ),
              IsOpen near ∧ Blueprint.complexify b ∈ near ∧ (∀ j, 0 < cap j) ∧ 0 ≤ reserve ∧
              ∀ a₀ : law.Answer, law.On a₀ univ → Contains (law.working a₀) need univ level powers →
                (law.working a₀).controls.jetOrder ≤ bound → (law.working a₀).controls.taylorOrder ≤ bound →
                model.SameBeforeCeiling ((law.working a₀).controls.withItems model) →
                (law.working a₀).controls.safeIntervalLength ≤ 1 →
                (∀ j, (law.working a₀).controls.maximumJoinEpsilon j ≤ cap j) →
                ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls Gx.graph near (law.working a₀).controls side jets c →
                  c.backstep + reserve < (law.working a₀).controls.backstep →
                  ∀ (_ : ∀ e ∈ univ, ClosedItems ((SolvedMembersHere).atom (lists kept) e).core (items e))
                    (_ : ∀ e ∈ univ, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger →
                      t ∈ ((SolvedMembersHere).atom (lists kept) e).core.ordinaryDomain)
                    (_ : ∀ e ∈ univ, OrdinaryRoomFits ((SolvedMembersHere).atom (lists kept) e).core (PacketRequest.empty c.ordinary)
                      { c.withItems (items e) with ordinaryDomainRequirements := [] })
                    (_ : ∀ e ∈ univ, RoomInRequirements (c.withItems (items e))) (_ : law.On a₀ univ)
                    (_ : (law.working a₀).controls.retainedJoins = c.retainedJoins)
                    (_ : ∀ x I, kept.Asked items univ x I → I.In ((law.working a₀).items x)),
                  ∃ a : SolvedReservedAnswer law (SolvedMembersHere).atom V' g' (lists kept) near kept,
                    a.old = a₀ ∧ a.working = ⟨c, items⟩ ∧ a.part = univ ∧ a.reserve = reserve := by
  obtain ⟨g', kept, shape, assemble⟩ :=
    exists_fittedCentralWorkingBuilder law Gx X V' short ρ anchors gShape equations ctx atlasE Dc ctxCore
      oldMark markNames background slot one firstMarks ρ0 limitMargin prepares lists backgroundFits
  refine ⟨g', kept, shape, fun items => ?_⟩
  obtain ⟨need, level, powers, holds, prepare⟩ := assemble univ ⟨0, mem_univ _⟩ items
  refine ⟨need, level, powers, holds, fun B model => ?_⟩
  obtain ⟨near, jets, cap, reserve, opened, germ, cap0, enough, solve⟩ := prepare B model
  refine ⟨near, jets, cap, reserve, opened, germ, cap0, by linarith, fun a₀ on contains orderJ orderT cls safe capped => ?_⟩
  obtain ⟨side, serve⟩ := solve a₀ on contains orderJ orderT cls safe capped
  exact ⟨side, fun c follows clock => serve c follows (by linarith)⟩

#print axioms exists_fittedCentralWorkingBuilder
#print axioms exists_fittedCentralWorkingBuilderWithCommonCap
#print axioms exists_fittedCentralInitialBuilder

end Hilbert16.CleanRoom.Series
