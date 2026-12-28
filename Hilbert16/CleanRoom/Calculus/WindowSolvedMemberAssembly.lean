import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.CutoffLosses
import Hilbert16.CleanRoom.Calculus.DefectSources
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.MarkEvaluation
import Hilbert16.CleanRoom.Calculus.MemberColumnDemands
import Hilbert16.CleanRoom.Calculus.MemberEstimates
import Hilbert16.CleanRoom.Calculus.MemberPoints
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeServed
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.OrdinaryColumnGrowth
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SheetMemberEstimates
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBandBounds
import Hilbert16.CleanRoom.Calculus.SolvedBandPaid
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedColumnMarks
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedGrowthDemands
import Hilbert16.CleanRoom.Calculus.SolvedGrowthOrders
import Hilbert16.CleanRoom.Calculus.SolvedGrowthPrice
import Hilbert16.CleanRoom.Calculus.SolvedGrowthShapes
import Hilbert16.CleanRoom.Calculus.SolvedGrowthTailControls
import Hilbert16.CleanRoom.Calculus.SolvedGrowthTailPlan
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedLabelSets
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedMemberAssembly
import Hilbert16.CleanRoom.Calculus.SolvedMemberBands
import Hilbert16.CleanRoom.Calculus.SolvedMemberBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberNodes
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedMemberPaysFor
import Hilbert16.CleanRoom.Calculus.SolvedMemberSteps
import Hilbert16.CleanRoom.Calculus.SolvedMemberTails
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.SolvedReplies
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SolvedSymbolRadius
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.Calculus.SolvedTerminalCover
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.SourceSteps
import Hilbert16.CleanRoom.Calculus.SymbolCeilingRequests
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TerminalJets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.WindowAtlasReads
import Hilbert16.CleanRoom.Calculus.WindowCentralRootBands
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowFringeReads
import Hilbert16.CleanRoom.Calculus.WindowMemberAtlasFloors
import Hilbert16.CleanRoom.Calculus.WindowOldAnswerReads
import Hilbert16.CleanRoom.Calculus.WindowRootAtlasReading
import Hilbert16.CleanRoom.Calculus.WindowServedBandReads
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetMemberEstimates
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.Calculus.WindowSolvedMemberAtlas
import Hilbert16.CleanRoom.Calculus.WindowSolvedMemberGrowth
import Hilbert16.CleanRoom.Calculus.WindowSolvedMemberNodes
import Hilbert16.CleanRoom.Calculus.WindowSolvedMemberSteps
import Hilbert16.CleanRoom.Calculus.WindowSolvedSymbolFloor
import Hilbert16.CleanRoom.Calculus.WindowTerminalReads
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSide
/-! # One solved member pays its items

A solved member with its constants fixes its old items before its items. For finitely many items it asks at the old members the
request of its kept items, with all derivatives up to the order of the sheets which serve its nodes, its labels and its backgrounds.
An old answer which contains this request pays, on the trials of one sheet service, the atlases of the member and of its backgrounds and
the steps which the nodes of its bands read; then the member has its estimates at points and its transitions on every family of a new
request which follows the old answer. With its growth and its good and safe columns it replies.
Source: `03-separation.tex:78–205,1107–1115`; `04-calculus.tex:46–158,280–313,407–429,494–537,889–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open Hilbert16.ExponentialMonomial (castLeaf)
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} {A₀ : ListAnswers (V.restrict frameCut) old g}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {V' : ServedChart C'}
  {branch : Space (n + k) → Space q} {near : Set (ComplexSpace n)} {g' : Fin v → PacketRequest m n k b → ℝ}
  {OldSafe : A₀.Answer → ∀ (c : PacketRequest m n k b) {ι : Type}, ControlledPacketTests F b c ι → ι → Set ℝ}
  {e : Fin v}

namespace MemberSetting

variable (useCentral : Bool) (M : MemberSetting (X.withOperandRoot useCentral) e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (equation : Fin q → Fin v) (ctx : Fin v)
  (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m) (free : ∀ T, (symbolSet T []).transitions = [])
  (band : ∀ T (t : TransitionRequest m), ∀ t' ∈ (symbolSet T [(t.sign, t.band)]).transitions, t'.band = t.band)

set_option quotPrecheck false in
local notation "operand" e:max => Series.coreWithRoot (old e).core useCentral

set_option quotPrecheck false in
local notation "SC" lists:max => listedCore (seriesCore G X.room X.path (operand e) (X.clean e) (X.positive e) (X.inside e) (X.marks e))
  X.tag X.direction lists

/-- The finite old demands and the depth are fixed before the
numerical trial plan of the selected working class.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,795–812,1018–1105`.
-/
theorem memberPayPlanAtOldControls {OldAnswer : Type}
    (working : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (onAll : OldAnswer → Prop)
    (fitOld : ∀ a e, onAll a → OrdinaryRoomFits (old e).core (PacketRequest.empty (working a).controls.ordinary)
      { (working a).member e with ordinaryDomainRequirements := [] } ∧
        BackgroundRoomFits (old e).core (PacketRequest.empty (working a).controls.ordinary) ((working a).member e) ∧
        RoomInRequirements ((working a).member e))
    (good : OldAnswer → ℝ → (Bool → Fin m → G.Lift) → Option (Fin m) → Set (Space (n + k)))
    (safe : OldAnswer → ∀ (c : PacketRequest m n k b) {ι : Type}, ControlledPacketTests F b c ι → ι → Set ℝ)
    (ρ : ℝ) (window : PacketRequest m n k b → ℝ)
    (marked : Prop)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (growthPrice : ∀ Q, g' e Q = M.growthPrice J equation ctx (M.paidSymbolSet J)
      (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) g (M.growthTails J).growthRequest Q)
    -- the sheets of the graph
    (rules : GraphRules G) (erased : ∀ φ sign j, G.erase (V'.mark φ sign j) = V.mark φ sign j)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    -- the equation members and the context member
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    -- the regularity of the equations
    {η η' : ℝ} (η0 : 0 < η) (η'0 : 0 ≤ η') (regular : RegularBelow S J M.c₀ η)
    (regular' : RegularBelow S (limitJacobian P) M.c₀ η')
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ Metric.closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    :
    ∀ items : Fin v → PacketRequest m n k b,
      ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ) (d : ℕ),
        (∀ x, (M.memberKept J equation ctx (M.paidSymbolSet J)
          (M.paidSymbolSet_free J) (M.paidSymbolSet_band J)).Holds (items e) x (need x)) ∧
        (∀ x, DemandsIn (M.need J equation ctx (M.paidSymbolSet J)
          (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) (items e) d x) (need x)) ∧
        ∀ sourceFloor : ℝ, ∃ bandFloor : ℝ, (0 < sourceFloor → 0 < bandFloor) ∧
        ∀ (fittedRooms : PacketRequest m n k b → ℕ → ℕ → OldAnswer → Set (ComplexSpace n))
    (orders : PacketRequest m n k b → ℕ → ℕ → OldAnswer → ℕ)
    (settled : PacketRequest m n k b → ℕ → ℕ → OldAnswer → PacketRequest m n k b → Prop)
    (Admitted : PacketRequest m n k b → ℕ → ℕ → OldAnswer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop)
    (Preparation : (Wi : PacketRequest m n k b) → (a : OldAnswer) → (d : ℕ) →
      {c : PacketRequest m n k b} → {ι : Type} → {A : ControlledPacketTests F b c ι} →
      WindowSheetService G V V'.mark branch J ρ (working a).controls A (d + 1) → Prop)
    (serves : ∀ (Wi : PacketRequest m n k b) (d B : ℕ) (a : OldAnswer), onAll a →
      (working a).controls.jetOrder ≤ B → (working a).controls.taylorOrder ≤ B →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b, TrialControls G (fittedRooms Wi d B a) (working a).controls side (orders Wi d B a) c → settled Wi d B a c →
        ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → Admitted Wi d B a A →
        ∃ Y : WindowSheetService G V V'.mark branch J ρ (working a).controls A (d + 1), Preparation Wi a d Y)
    (oldReply : ∀ (Wi : PacketRequest m n k b) (a : OldAnswer) (d : ℕ), onAll a → ∀ {c : PacketRequest m n k b} {ι : Type}
      {A : ControlledPacketTests F b c ι},
      ∀ Y : WindowSheetService G V V'.mark branch J ρ (working a).controls A (d + 1),
        Preparation Wi a d Y →
        if 0 < sourceFloor then Y.MarkedMemberRepliesAtFloor frameCut old g (W := working a) sourceFloor
        else Y.MarkedMemberReplies frameCut old g (W := working a))
    (mainRoot : useCentral = false → ∀ (Wi : PacketRequest m n k b) (d B : ℕ) (a : OldAnswer) {c : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b c ι),
      A.InAngularRooms → V'.carrier.Carries A → Admitted Wi d B a A →
      ∀ i sign (j : Fin m), j.val = 0 → ∀ z ∈ ((A.test i).geometry.room sign j).domain,
        RootReadAt (old e).core.toPacketAtlas (A.test i) (V'.mark (A.test i).path.freeLog) sign j z)
    -- the cleaned steps and the coefficient rooms of the last band on the trials
    (trimmed : ∀ (Wi : PacketRequest m n k b) (d : ℕ) (a : OldAnswer), onAll a → ∀ {c : PacketRequest m n k b} {ι : Type}
      {A : ControlledPacketTests F b c ι} (Y : WindowSheetService G V V'.mark branch J ρ (working a).controls A (d + 1)), Preparation Wi a d Y →
      ∃ (H₀ : RateThreshold m) (K₀ : ℝ), CommonFar Y.serving.actual H₀ ∧
        ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
          TrimmedAt (memberClean (X.clean e) s) j src (prefixOf j.castSucc ν) →
          (∃ a ∈ (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) src).tree.children sign j
            (prefixOf j.castSucc ν), a < 0) →
          OldStepAsked (M.need J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J)
            (M.paidSymbolSet_band J) Wi d) e equation (memberSymbolAsk (M.β J) (M.oldItems J) Wi) s src
            ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
          ∃ next' : Y.Index → Bool → Fin m → Tag, (∀ i (h : j.val + 1 < m), next' i sign j = Y.old i sign ⟨j.val + 1, h⟩) ∧
            StepsPaidAt Y.serving.actual Y.trials.point Y.trialOwner Y.old next' (fun sign j => S.context.logarithm sign j j)
              (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) src) true [⟨sign, j, prefixOf j.castSucc ν, β⟩] d H₀ K₀)
    (graphNear : ∀ Wi d B a, ∀ t ∈ fittedRooms Wi d B a, t ∈ G.ordinary.complexDomain →
      G.ordinary.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ)
    -- the same germs at the seeds and at the marks
    (germs : ∀ (Wi : PacketRequest m n k b) (lists : ItemDomainLists m n b) {c : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
      ∀ seed : ∀ i, PacketFlagEvaluation (SC lists) ((A.withItems Wi).test i),
      (marked → ∀ i, (seed i).lift = V'.mark (A.test i).path.freeLog) → ∃ Hg : RateThreshold m, CommonFar A Hg ∧
        ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → Hg.Ready (A.test i).path z.re →
          SameGerms (SC lists) sign j ((seed i).lift sign j) (V'.mark (A.test i).path.freeLog sign j) ((A.test i).input z) ∧
            SameGerms (SC lists) sign j (V'.mark (A.test i).path.freeLog sign j) ((seed i).lift sign j) ((A.test i).input z))
    -- only the separate old column reads that exceed the owning scale
    (columns : ∀ (Wi : PacketRequest m n k b) (d : ℕ) (a : OldAnswer), onAll a →
      MemberColumnDemands (S := S) old (working a) g e ctx equation (X.clean e) ((M.oldItems J).all Wi) d →
      ∀ δ : ℝ, 0 < δ → ∀ (lists : ItemDomainLists m n b) {c : PacketRequest m n k b}
      {ι : Type} (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
      ∀ (Y : WindowSheetService G V V'.mark branch J ρ (working a).controls A (d + 1))
        (seed : ∀ i, PacketFlagEvaluation (SC lists) ((A.withItems Wi).test i)), Preparation Wi a d Y →
        ∀ {Hp Hs : RateThreshold m}, CommonFar A Hp → CommonFar A Hs →
      ∀ K p : ℝ, 0 ≤ K →
      (∀ s, BandsRead (memberAtlas (operand e) s) (memberClean (X.clean e) s) A
        (fun i => V'.mark (A.test i).path.freeLog) ((M.oldItems J).all Wi) d Hp M.c₀ K (bandSize A K) (bandMass A K p)) →
      (∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → Hs.Ready (A.test i).path z.re →
        Nonempty (MarkedColumnSheet Y i sign j z)) →
      ∃ (Hc : RateThreshold m) (Kc : ℝ), CommonFar A Hc ∧ 0 < Kc ∧
        ∀ i (u : ℝ), (u ∈ safe a c A i ∨ (A.test i).geometry.commonStart < u ∧ ForwardTarget A Hc i u ∧
          GoodWindows (A.test i) c.collarWindowConstant (Icc (u - window c) (u + window c))
            (packetRealSourcePath (A.test i)) (good a δ (seed i).lift) u) →
          ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow Hc z.re →
            Hilbert16.OwningSymbols.ColumnPoint (A.test i) u sign j z → z ∉ ((A.test i).geometry.room sign j).fringe →
            (((A.test i).geometry.determination sign j).scale j z).re < (A.test i).path.enteringExceptional j →
            ∀ s, QuietReadAt (memberAtlas (operand e) s) (memberClean (X.clean e) s) (A.test i)
              (V'.mark (A.test i).path.freeLog) ((M.oldItems J).all Wi) d M.c₀ Kc sign j z),
          MemberPaysAtOldControls (G := G) V' g' working onAll good safe (X.withOperandRoot useCentral).atom e window
            items need level powers d fittedRooms orders settled Admitted marked
            (if 0 < sourceFloor then some bandFloor else none) := by
  classical
  let symbolSet := M.paidSymbolSet J
  have free := M.paidSymbolSet_free J
  have band := M.paidSymbolSet_band J
  have gCeiling (Q Q' : PacketRequest m (n + q) k (Fin.append b u)) (same : Q.SameBeforeCeiling Q') :
      g ctx Q = g ctx Q' :=
    gShape ctx Q Q' ⟨same.labels.symm, same.domainUses.symm, same.transitions.symm, same.derivatives.symm⟩
  have tails := M.paidTails J
  have symbolRooms (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) :=
    symbolRooms_withSymbolRadius (contextSymbols S) (operand e) (nodeBudgets (M.β J))
      (tailSymbolSet (contextSymbols S) (operand e) (X.clean e) (nodeBudgets (M.β J))) (X.clean e) T bands
  have rawRooms (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) :=
    rawRooms_withSymbolRadius (contextSymbols S) (operand e) (nodeBudgets (M.β J))
      (tailSymbolSet (contextSymbols S) (operand e) (X.clean e) (nodeBudgets (M.β J))) T bands
  let growthTails := M.growthTails J
  intro items
  -- the items of the member, their longest word, the demands and the nodes
  let N : ℕ := (items e).derivatives.sup List.length
  have words : ∀ w ∈ (items e).derivatives, w.length ≤ N := fun w hw => Finset.le_sup (f := List.length) hw
  obtain ⟨XJ, Xd, wJ, wX, est⟩ := window_sheet_member_estimates_at_lists X.room X.path (operand e) (X.clean e) (X.positive e)
    (X.inside e) (X.marks e) X.tag X.direction M.logs M.backAtlas M.gain0 M.c0 M.low N
  obtain ⟨NnJ, δJ, αJ, δJ0, bandJ⟩ := (window_member_nodes_at (G := G) (operand e) (X.clean e) J M.c0 M.gain0 M.lt M.p1 M.least) M.keptJ XJ wJ
  choose NnT δT αT δT0 bandT using fun tr => (window_member_nodes_at (G := G) (operand e) (X.clean e) J M.c0 M.gain0 M.lt M.p1 M.least) (M.kept tr) (Xd tr) (wX tr)
  -- the growth of the labels and of the backgrounds
  obtain ⟨Ng, grow⟩ := M.labelItems.choose_spec.2 (mainLabelsOf X.room X.path (operand e) (X.clean e) (X.positive e) (X.inside e)
    (X.marks e) X.tag X.direction ItemDomainLists.empty (items e)) N
  choose Nb growB using fun l => (M.backItems l).choose_spec.2 (backLabelsOf X.room X.path (operand e) (X.clean e) (X.positive e)
    (X.inside e) (X.marks e) X.tag X.direction ItemDomainLists.empty (items e)) N
  obtain ⟨Nf, flat⟩ := exists_flat_growth_ge X.room X.path (operand e) (X.clean e) (X.positive e) (X.inside e) (X.marks e) X.tag
    X.direction ItemDomainLists.empty M.c0 N
  -- the order of the sheets
  let NT : ℕ := (items e).transitions.foldr (fun tr acc => max (NnT tr) acc) 0
  obtain ⟨Ngrowth, growthOrder⟩ := M.exists_growthOrder_below (items e)
  let Nnodes : ℕ := max (max NnJ NT) (max (max Ng (Finset.univ.sup Nb)) Nf)
  let Ns : ℕ := max Nnodes Ngrowth
  have nodeOrder : Nnodes ≤ Ns := le_max_left _ _
  have hJ : NnJ ≤ Ns := (le_max_of_le_left (le_max_left _ _) : NnJ ≤ Nnodes).trans nodeOrder
  have hT (tr : TransitionRequest m) (htr : tr ∈ (items e).transitions) : NnT tr ≤ Ns :=
    (le_foldr_max NnT _ tr htr).trans ((le_max_of_le_left (le_max_right _ _) : NT ≤ Nnodes).trans nodeOrder)
  have hg : Ng ≤ Ns := (show Ng ≤ Nnodes from le_max_of_le_right (le_max_of_le_left (le_max_left _ _))).trans nodeOrder
  have hb (l : Fin m) : Nb l ≤ Ns :=
    (Finset.le_sup (Finset.mem_univ l)).trans
      ((le_max_of_le_right (le_max_of_le_left (le_max_right _ _)) : Finset.univ.sup Nb ≤ Nnodes).trans nodeOrder)
  have hf : Nf ≤ Ns := (show Nf ≤ Nnodes from le_max_of_le_right (le_max_right _ _)).trans nodeOrder
  obtain ⟨extraGrowth, levelGrowth, controlsGrowth⟩ := growthTails.exists_control_bounds (items e) Ns (g ctx)
  -- the tail requests of the owning symbols fixed for the parts of the old items, their words and orders, and their side needs
  let parts := partsOf (M.oldItems J) (items e)
  let r : ℕ := parts.length
  let sym (j : Fin m) (i : Fin q) (im : Bool) := contextSymbols S j (unknownDerivativeSlot n k i im)
  choose R₀ Q₀ hR₀ hQ₀ ext₀ guard₀ joins₀ words₀ labels₀ asks₀ keptR keptQ using tails
  let model (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) := R₀ (parts.get p).1 (parts.get p).2 Ns j i im
  obtain ⟨factor, factorPositive, factorLe, factorPays⟩ := exists_contextSymbolFactorFloor S model
  let DR (y : Fin r × Fin m × Fin q × Bool) := (sym y.2.1 y.2.2.1 y.2.2.2).demand
    (R₀ (parts.get y.1).1 (parts.get y.1).2 Ns y.2.1 y.2.2.1 y.2.2.2) (hR₀ _ _ _ _ _ _)
  let DQ (y : Fin r × Fin m × Fin q × Bool) := (sym y.2.1 y.2.2.1 y.2.2.2).demand
    (Q₀ (parts.get y.1).1 (parts.get y.1).2 Ns y.2.1 y.2.2.1 y.2.2.2) (hQ₀ _ _ _ _ _ _)
  obtain ⟨Dw₀, hDw₀⟩ : ∃ D : ℕ, ∀ y : Fin r × Fin m × Fin q × Bool,
      (DR y).derivatives.sup List.length + (DQ y).derivatives.sup List.length ≤ D :=
    ⟨_, fun y => Finset.le_sup (f := fun y => (DR y).derivatives.sup List.length + (DQ y).derivatives.sup List.length)
      (Finset.mem_univ y)⟩
  obtain ⟨Lv₀, hLv₀⟩ : ∃ L : ℕ, ∀ y : Fin r × Fin m × Fin q × Bool, ⌈(sym y.2.1 y.2.2.1 y.2.2.2).sideNeed
      (R₀ (parts.get y.1).1 (parts.get y.1).2 Ns y.2.1 y.2.2.1 y.2.2.2) (g ctx (DR y))⌉₊ + (DR y).jetOrder + (DR y).taylorOrder +
      (DQ y).jetOrder + (DQ y).taylorOrder ≤ L :=
    ⟨_, fun y => Finset.le_sup (f := fun y => ⌈(sym y.2.1 y.2.2.1 y.2.2.2).sideNeed
      (R₀ (parts.get y.1).1 (parts.get y.1).2 Ns y.2.1 y.2.2.1 y.2.2.2) (g ctx (DR y))⌉₊ + (DR y).jetOrder + (DR y).taylorOrder +
      (DQ y).jetOrder + (DQ y).taylorOrder) (Finset.mem_univ y)⟩
  let Dw := max Dw₀ extraGrowth
  let Lv := max Lv₀ levelGrowth
  have hDw y := (hDw₀ y).trans (show Dw₀ ≤ Dw from le_max_left _ _)
  have hLv y := (hLv₀ y).trans (show Lv₀ ≤ Lv from le_max_left _ _)
  refine ⟨M.need J equation ctx symbolSet free band (items e) (Ns + Dw), m + 6 + Lv, [], Ns,
    fun x => MemberKept.holds_request _ _ _ _ x, ?_, ?_⟩
  · intro x
    refine ⟨subset_rfl, ?_, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
    exact fun w hw => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr
      ((Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mp hw).trans (Nat.le_add_right Ns Dw))
  intro sourceFloor
  let rawFloor := (factor * sourceFloor) * (factor * sourceFloor)
  let flatFloor := sourceFloor * sourceFloor
  let fringe := M.demands.choose_spec.choose_spec.2.choose
  let bandFloor := min (min rawFloor flatFloor / 2) fringe
  refine ⟨bandFloor, ?_,
    fun fittedRooms orders settled Admitted Preparation serves oldReply mainRoot trimmed graphNear germs columns B a onU contains orderJ orderT => ?_⟩
  · intro positive
    exact lt_min (div_pos (lt_min (mul_pos (mul_pos factorPositive positive) (mul_pos factorPositive positive))
      (mul_pos positive positive)) two_pos) M.demands.choose_spec.choose_spec.2.choose_spec.1
  -- the old answer
  have inW (x : Fin v) : DemandsIn (M.need J equation ctx symbolSet free band (items e) (Ns + Dw) x) ((working a).member x) := by
    have h := contains.demands x (mem_univ x)
    exact ⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩
  -- the tail requests at the controls of the context member, whose closed room lies in its named neighbourhoods
  let W := (working a).member ctx
  have roomIn : RoomInRequirements W := (fitOld a ctx onU).2.2
  let R' (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) := withCeilingOf (R₀ (parts.get p).1 (parts.get p).2 Ns j i im) W
  let Q (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) := withCeilingOf (Q₀ (parts.get p).1 (parts.get p).2 Ns j i im) W
  have hR (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) : TailRequest j (R' j i im p) := tailRequest_withCeilingOf W (hR₀ _ _ _ _ _ _)
  have hQ (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) : TailRequest j (Q j i im p) := tailRequest_withCeilingOf W (hQ₀ _ _ _ _ _ _)
  have symIn (p : Fin r) := symbols_in (contextSymbols S) (operand e) (X.clean e) e equation ctx symbolSet (nodeBudgets (M.β J))
    (M.oldItems J) free band (items e) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos) (List.mem_iff_get.mpr ⟨p, rfl⟩)
  have wordsD (y : Fin r × Fin m × Fin q × Bool) : (DR y).derivatives ⊆ (M.need J equation ctx symbolSet free band (items e) (Ns + Dw) ctx).derivatives ∧
      (DQ y).derivatives ⊆ (M.need J equation ctx symbolSet free band (items e) (Ns + Dw) ctx).derivatives := by
    have hy := hDw y
    refine ⟨fun w hw => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr ?_, fun w hw => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr ?_⟩
    · have := Finset.le_sup (f := List.length) hw
      omega
    · have := Finset.le_sup (f := List.length) hw
      omega
  have jetW : m + 6 + Lv ≤ W.jetOrder := contains.jet
  have taylorW : m + 6 + Lv ≤ W.taylorOrder := contains.taylor
  have ref (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) : ((sym j i im).demand (R' j i im p) (hR j i im p)).Refines W := by
    have kept := keptR (parts.get p).1 (parts.get p).2 Ns j i im
    have o := hLv (p, j, i, im)
    obtain ⟨smaller, larger⟩ := kept.room_in (symIn p) (inW ctx) roomIn
    refine symbol_refines_withCeilingOf (sym j i im) (retainedSymbols_ceilingRead S.context S.contextData j _) (hR₀ _ _ _ _ _ _)
      ((kept.demandsIn (symIn p) (wordsD (p, j, i, im)).1).trans (inW ctx)) ?_ ?_ ?_ smaller larger
    · rw [joins₀]
      exact Finset.empty_subset _
    · exact le_trans (by omega : (DR (p, j, i, im)).jetOrder ≤ m + 6 + Lv) jetW
    · exact le_trans (by omega : (DR (p, j, i, im)).taylorOrder ≤ m + 6 + Lv) taylorW
  have ref' (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) : ((sym j i im).demand (Q j i im p) (hQ j i im p)).Refines W := by
    have kept := keptQ (parts.get p).1 (parts.get p).2 Ns j i im
    have o := hLv (p, j, i, im)
    obtain ⟨smaller, larger⟩ := kept.room_in (symIn p) (inW ctx) roomIn
    refine symbol_refines_withCeilingOf (sym j i im) (retainedSymbols_ceilingRead S.context S.contextData j _) (hQ₀ _ _ _ _ _ _)
      ((kept.demandsIn (symIn p) (wordsD (p, j, i, im)).2).trans (inW ctx)) ?_ ?_ ?_ smaller larger
    · rw [← (ext₀ _ _ _ _ _ _).retainedJoins, joins₀]
      exact Finset.empty_subset _
    · exact le_trans (by omega : (DQ (p, j, i, im)).jetOrder ≤ m + 6 + Lv) jetW
    · exact le_trans (by omega : (DQ (p, j, i, im)).taylorOrder ≤ m + 6 + Lv) taylorW
  have sideN (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) : (sym j i im).sideNeed (R' j i im p)
      (g ctx ((sym j i im).demand (R' j i im p) (hR j i im p))) ≤ (R' j i im p).minimumSideWeight := by
    have same := sameBeforeCeiling_withCeilingOf (R₀ (parts.get p).1 (parts.get p).2 Ns j i im) W
    have dsame := retainedSymbols_ceilingRead S.context S.contextData j (unknownDerivativeSlot n k i im) _ _ (hR₀ _ _ _ _ _ _)
      (hR j i im p) same
    have hK : g ctx ((sym j i im).demand (R' j i im p) (hR j i im p)) = g ctx (DR (p, j, i, im)) := (gCeiling _ _ dsame).symm
    have hS : (sym j i im).sideNeed (R' j i im p) (g ctx (DR (p, j, i, im))) =
        (sym j i im).sideNeed (R₀ (parts.get p).1 (parts.get p).2 Ns j i im) (g ctx (DR (p, j, i, im))) :=
      (Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols_sideBeforeCeiling S.context S.contextData j (unknownDerivativeSlot n k i im) _ _ same _).symm
    rw [hK, hS]
    have o : ⌈(sym j i im).sideNeed (R₀ (parts.get p).1 (parts.get p).2 Ns j i im) (g ctx (DR (p, j, i, im)))⌉₊ +
        (DR (p, j, i, im)).jetOrder + (DR (p, j, i, im)).taylorOrder + (DQ (p, j, i, im)).jetOrder +
        (DQ (p, j, i, im)).taylorOrder ≤ Lv := hLv (p, j, i, im)
    have side : ((m + 6 + Lv : ℕ) : ℝ) ≤ W.minimumSideWeight := contains.side
    calc _ ≤ (⌈(sym j i im).sideNeed (R₀ (parts.get p).1 (parts.get p).2 Ns j i im) (g ctx (DR (p, j, i, im)))⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((m + 6 + Lv : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      _ ≤ W.minimumSideWeight := side
  have labs (s : Option (Fin m)) (j : Fin m) (i : Fin q) (im : Bool) :
      ∀ y ∈ itemLabels (contextSymbols S) (memberAtlas (operand e) s) (memberClean (X.clean e) s) ((M.oldItems J).all (items e))
        (.symbol j i im), ∃ p, y ∈ (Q j i im p).labels := by
    intro y hy
    obtain ⟨o, ho, hy⟩ := exists_mem_itemLabels hy
    obtain ⟨Pt, hP, hoP⟩ := exists_part_of_mem_all ho
    have hP' : Pt ∈ parts := hP
    obtain ⟨p, hp⟩ := List.mem_iff_get.mp hP'
    refine ⟨p, ?_⟩
    show y ∈ (Q₀ (parts.get p).1 (parts.get p).2 Ns j i im).labels
    rw [hp]
    exact labels₀ _ _ _ _ _ _ s (itemLabels_mono (Finset.singleton_subset_iff.mpr hoP) _ hy)
  have asks (j : Fin m) (i : Fin q) (im : Bool) :
      ∀ τ ∈ memberSymbolAsk (M.β J) (M.oldItems J) (items e) j i im, ∃ p, τ ∈ (R' j i im p).transitions := by
    intro τ hτ
    obtain ⟨Pt, hP, hτP⟩ := exists_part_of_mem_ask hτ
    have hP' : Pt ∈ parts := hP
    obtain ⟨p, hp⟩ := List.mem_iff_get.mp hP'
    refine ⟨p, ?_⟩
    show τ ∈ (R₀ (parts.get p).1 (parts.get p).2 Ns j i im).transitions
    rw [hp]
    exact asks₀ _ _ _ _ _ _ τ hτP
  let gE : Fin q → ℝ := fun r => |g (equation r) ((working a).member (equation r))|
  let gT : Fin m × Fin q × Bool × Fin r → ℝ := fun y =>
    |(sym y.1 y.2.1 y.2.2.1).growth (Q y.1 y.2.1 y.2.2.1 y.2.2.2)
      (g ctx ((sym y.1 y.2.1 y.2.2.1).demand (Q y.1 y.2.1 y.2.2.1 y.2.2.2) (hQ y.1 y.2.1 y.2.2.1 y.2.2.2)))|
  obtain ⟨κb, hκb⟩ : ∃ κb : ℝ, κb = |g e ((working a).member e)| + ∑ r, gE r + ∑ y, gT y := ⟨_, rfl⟩
  have sE : 0 ≤ ∑ r, gE r := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have sT : 0 ≤ ∑ y, gT y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have κb0 : 0 ≤ κb := by rw [hκb]; have := abs_nonneg (g e ((working a).member e)); linarith
  have boundx : |g e ((working a).member e)| ≤ κb := by rw [hκb]; linarith
  have boundE (r : Fin q) : |g (equation r) ((working a).member (equation r))| ≤ κb := by
    have := Finset.single_le_sum (f := gE) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
    rw [hκb]
    have := abs_nonneg (g e ((working a).member e))
    change gE r ≤ _
    linarith
  have boundT (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) : gT (j, i, im, p) ≤ κb := by
    have := Finset.single_le_sum (f := gT) (fun _ _ => abs_nonneg _) (Finset.mem_univ (j, i, im, p))
    rw [hκb]
    have := abs_nonneg (g e ((working a).member e))
    linarith
  -- the side weight and the jets
  obtain ⟨side₀, trial⟩ := serves (items e) Ns B a onU orderJ orderT
  let Kb : ℝ := (Nat.card (Option (Fin m)) : ℝ) * ((Nat.card (Source m q) : ℝ) * κb)
  have Kb0 : 0 ≤ Kb := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) κb0)
  let wJ' : MemberNode m → ℝ := fun i => 24 * (Kb + 1) / δJ i
  let wT' : TransitionRequest m → MemberNode m → ℝ := fun tr i => 24 * (Kb + 1) / δT tr i
  have wJ0 (i : MemberNode m) : 0 ≤ wJ' i := div_nonneg (by linarith) (δJ0 i).le
  have wT0 (tr : TransitionRequest m) (i : MemberNode m) : 0 ≤ wT' tr i := div_nonneg (by linarith) (δT0 tr i).le
  let sideS : ℝ := ∑ i, wJ' i + ∑ tr ∈ (items e).transitions.toFinset, ∑ i, wT' tr i
  have sJ0 : 0 ≤ ∑ i, wJ' i := Finset.sum_nonneg fun i _ => wJ0 i
  have sT0 : 0 ≤ ∑ tr ∈ (items e).transitions.toFinset, ∑ i, wT' tr i :=
    Finset.sum_nonneg fun tr _ => Finset.sum_nonneg fun i _ => wT0 tr i
  refine ⟨max side₀ sideS, fun c follows roomPaid listsF w index p hp closed ordinaryC fitsC fitsBackC ι A rooms carries admitted seed lifts seedMarks δ δ0 => ?_⟩
  subst hp
  let lists : ItemDomainLists m n b := listsF (index p)
  -- the sheet service over the family
  have trialC : TrialControls G (fittedRooms (items (index p)) Ns B a) (working a).controls side₀
      (orders (items (index p)) Ns B a) c :=
    { follows.toTrialControls with
      side_le := (le_max_left _ _).trans follows.side_le
      jets_le := (le_max_left _ _).trans follows.jets_le
      taylor_le := (le_max_left _ _).trans follows.taylor_le }
  obtain ⟨Y, prepared⟩ := trial c trialC roomPaid ι A rooms carries admitted
  have trialReply := oldReply (items (index p)) a Ns onU Y prepared
  have replyOnTrials : Y.MarkedMemberReplies frameCut old g (W := working a) := by
    by_cases positive : 0 < sourceFloor
    · rw [ite_eq_left positive] at trialReply
      exact trialReply.toMarkedReplies
    · simpa only [ite_eq_right positive] using trialReply
  have low₁ : m + 6 ≤ c.taylorOrder := (le_max_right _ _).trans follows.taylor_le
  have low' : m + 6 ≤ (working a).controls.taylorOrder := le_trans (Nat.le_add_right _ _) contains.taylor
  have wordsx (x : Fin v) : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ Ns →
      w ∈ ((working a).member x).derivatives :=
    fun w hw => (inW x).words (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr (hw.trans (Nat.le_add_right _ _)))
  -- what the old answer pays for the atlases
  have mainLabels :=
    (main_labels_asked (contextSymbols S) (operand (index p)) (X.clean (index p)) (index p) equation ctx symbolSet
      (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos)).trans
      (inW (index p)).labels
  have backgroundLabels (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val)
      (asked : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ itemLabels (contextSymbols S)
        ((operand (index p)).backgroundAtlas l) true ((M.oldItems J).all (items (index p))) .main) :=
    (inW (index p)).uses _ (back_uses_asked (contextSymbols S) (operand (index p)) (X.clean (index p)) (index p)
      equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos)
      l sign j α asked)
  have equationLabels (s : Option (Fin m)) (r : Fin q) :=
    (equation_labels_asked (contextSymbols S) (operand (index p)) (X.clean (index p)) (index p) equation ctx symbolSet
      (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos) s r).trans
      (inW (equation r)).labels
  have payments : ∃ (H : RateThreshold m) (κ K pp Mf K₀ p₀ : ℝ) (next : Y.Index → Bool → Fin m → Tag),
      κ ≤ Nat.card (Option (Fin m)) * (Nat.card (Source m q) * κb) ∧
      (0 < sourceFloor → rawFloor ≤ pp ∧ flatFloor ≤ p₀) ∧
      ∀ s, WindowAtlasPaid (contextSymbols S) (memberAtlas (old (index p)).core s) (memberClean (X.clean (index p)) s)
        Y ((M.oldItems J).all (items (index p))) Ns H κ K pp Mf K₀ p₀ next := by
    by_cases positive : 0 < sourceFloor
    · rw [ite_eq_left positive] at trialReply
      obtain ⟨H, κ, K, Mf, K₀, next, κle, paid⟩ := Y.exists_member_atlasPaid_of_marked_members_atFloor (x := index p) rfl
        M.backAtlas le_rfl (fun r => M.equation_zero r) (PacketRequest.refines_refl _) boundx (wordsx _)
        mainLabels backgroundLabels atlasE (fun r => (working a).member (equation r))
        (fun _ => PacketRequest.refines_refl _) (fun r => wordsx (equation r)) equationLabels boundE Dc ctxCore
        model factorPositive factorLe positive factorPays
        (fun j i im => ⟨R' j i im, Q j i im, hR j i im, hQ j i im,
          fun p => ⟨sameBeforeCeiling_withCeilingOf (model j i im p) W, growthExtension_withCeilingOf (ext₀ _ _ _ _ _ _) W,
            guard₀ _ _ _ _ _ _, ref j i im p, ref' j i im p, sideN j i im p, words₀ _ _ _ _ _ _, boundT j i im p⟩,
          fun s => labs s j i im⟩) trialReply
      exact ⟨H, κ, K, rawFloor, Mf, K₀, flatFloor, next, κle, fun _ => ⟨le_rfl, le_rfl⟩, paid⟩
    · obtain ⟨H, κ, K, pp, Mf, K₀, p₀, next, κle, paid⟩ := Y.exists_member_atlasPaid_of_marked_members (x := index p) rfl
        M.backAtlas le_rfl (fun r => M.equation_zero r) (PacketRequest.refines_refl _) boundx (wordsx _)
        mainLabels backgroundLabels atlasE (fun r => (working a).member (equation r))
        (fun _ => PacketRequest.refines_refl _) (fun r => wordsx (equation r)) equationLabels boundE Dc ctxCore
        (fun s j i im => ⟨r, R' j i im, Q j i im, hR j i im, hQ j i im,
          fun p => ⟨growthExtension_withCeilingOf (ext₀ _ _ _ _ _ _) W,
            guard₀ _ _ _ _ _ _, ref j i im p, ref' j i im p, sideN j i im p, words₀ _ _ _ _ _ _, boundT j i im p⟩,
          labs s j i im⟩) replyOnTrials
      exact ⟨H, κ, K, pp, Mf, K₀, p₀, next, κle, fun h => (positive h).elim, paid⟩
  obtain ⟨Hp, κ, K, pp, Mf, K₀, p₀, next, κle, floorLe, paid⟩ := payments
  -- the convex compact set of the terminal reads and the fitting rooms of the old members
  obtain ⟨Zc, convexZ, compactZ, germZ, subZ, radiusZ, boxZ, roomZ⟩ :=
    Y.exists_terminalReadRoom follows.toTrialControls ρ0 (graphNear _ _ _ _)
  have marginZ := fun sign w hw => limitMargin sign w (radiusZ hw)
  have fitsOld (x : Fin v) := (fitOld a x onU).1
  -- the leaf set lies in the balls of the radii of the symbols which the context member asks
  have symbolBall (Pt : Finset (OldItem m q) × List (Bool × Fin m)) (hPt : Pt ∈ partsOf (M.oldItems J) (items (index p)))
      (ρs : ℝ) (hρ : ρs ∈ (symbolSet Pt.1 Pt.2).radii) : Zc ⊆ Metric.ball (fun l => ((Fin.append b u l : ℝ) : ℂ)) ρs := by
    have named := (inW ctx).named _ ((symbols_in (contextSymbols S) (operand (index p)) (X.clean (index p)) (index p) equation ctx
      symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos)
      hPt).radii ρs hρ)
    exact subZ.trans (roomIn _ named (Metric.ball_mem_nhds _ ((symbolSet Pt.1 Pt.2).radii_pos ρs hρ)))
  -- the coefficient rooms of the children of the old steps of the main source and of the equations from the fitting rooms
  have stepRoomsY : ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
      OldStepAsked (fun y => (working a).member y) (index p) equation (memberSymbolAsk (M.β J) (M.oldItems J) (items (index p))) s
        src ⟨sign, j, prefixOf j.castSucc ν, β⟩ → j.val + 1 = m → ∀ y ∈ Set.range Y.trials.input,
      ∀ a' ∈ (packetAtlas (contextSymbols S) (memberAtlas (old (index p)).core s) src).tree.children sign j (prefixOf j.castSucc ν),
      a' < max 0 β + 1 → ∀ h : (PacketLabel.child j (prefixOf j.castSucc ν) a').1.val = m,
        (fun l => y (Fin.castAdd k l)) ∈ coefficientRoom (packetAtlas (contextSymbols S) (memberAtlas (old (index p)).core s) src) sign
          (castLeaf _ h) := by
    intro s sign j src ν β ask lastBand y hy a' ha' lt h
    have inZ : (fun l => y (Fin.castAdd k l)) ∈ Zc := by
      obtain ⟨i, rfl⟩ := hy
      have e : (fun l => Y.trials.input i (Fin.castAdd k l)) = ordinaryPart (n + q) k (Y.trials.input i) := by
        funext l
        simp only [ordinaryPart, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
      rw [e]
      exact boxZ i
    cases src with
    | main =>
      cases s with
      | none =>
        have fit := (fitsOld (index p)).1 sign (PacketLabel.child j (prefixOf j.castSucc ν) a') (Fin.ext h)
          (Or.inr (Or.inr ⟨⟨sign, j, prefixOf j.castSucc ν, β⟩, ask, List.not_mem_nil, a', lt, Or.inl ⟨rfl, ha', rfl⟩⟩))
        exact subset_coefficientRoom _ sign _ convexZ.isPreconnected germZ (subZ.trans fit) inZ
      | some l =>
        have background := (fitOld a (index p) onU).2.1
        have fit := background l sign (PacketLabel.child j (prefixOf j.castSucc ν) a') (Fin.ext h)
          (Or.inr (Or.inr (Or.inl ⟨⟨sign, j, prefixOf j.castSucc ν, β⟩, ask.1, List.not_mem_nil, rfl, a', lt, ha', rfl⟩)))
        exact subset_coefficientRoom _ sign _ convexZ.isPreconnected germZ (subZ.trans fit) inZ
    | equation r =>
      have e : packetAtlas (contextSymbols S) (memberAtlas (old (index p)).core s) (.equation r) = (old (equation r)).core.toPacketAtlas :=
        (atlasE r).symm
      rw [e] at ha' ⊢
      have ask' : (⟨sign, j, prefixOf j.castSucc ν, β⟩ : TransitionRequest m) ∈ ((working a).member (equation r)).transitions := by
        cases s <;> exact ask
      have fit := (fitsOld (equation r)).1 sign (PacketLabel.child j (prefixOf j.castSucc ν) a') (Fin.ext h)
        (Or.inr (Or.inr ⟨⟨sign, j, prefixOf j.castSucc ν, β⟩, ask', List.not_mem_nil, a', lt, Or.inl ⟨rfl, ha', rfl⟩⟩))
      exact subset_coefficientRoom _ sign _ convexZ.isPreconnected germZ (subZ.trans fit) inZ
    | symbol j' i' im =>
      have ask' : (⟨sign, j, prefixOf j.castSucc ν, β⟩ : TransitionRequest m) ∈
          memberSymbolAsk (M.β J) (M.oldItems J) (items (index p)) j' i' im := by
        cases s <;> exact ask
      obtain ⟨Pt, hPt, hτ⟩ := exists_part_of_mem_ask ask'
      obtain ⟨ρs, hρ, ballIn⟩ := symbolRooms Pt.1 Pt.2
      exact (ballIn s j' i' im sign).2 j ν β hτ lastBand a' ha' lt h (symbolBall Pt hPt ρs hρ inZ)
  let finiteAsk := M.need J equation ctx symbolSet free band (items (index p)) Ns
  have within (x : Fin v) : DemandsIn (finiteAsk x) ((working a).member x) := by
    refine DemandsIn.trans ?_ (inW x)
    exact ⟨fun _ h => h, fun w hw => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr
      ((Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mp hw).trans (Nat.le_add_right _ _)),
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  -- what the old answer pays for the steps
  obtain ⟨Hs, Ks, commonS, steps⟩ := Y.exists_member_steps_of_marked_members (x := index p) rfl M.backAtlas (wordsx _) atlasE
    (fun r => wordsx (equation r)) Dc ctxCore (symbolAsk := memberSymbolAsk (M.β J) (M.oldItems J) (items (index p)))
    (fun j i im => ⟨r, R' j i im, Q j i im, hR j i im, hQ j i im, fun p => ⟨growthExtension_withCeilingOf (ext₀ _ _ _ _ _ _) W,
      guard₀ _ _ _ _ _ _, ref j i im p, ref' j i im p, sideN j i im p, words₀ _ _ _ _ _ _⟩, asks j i im⟩)
    within (trimmed (items (index p)) Ns a onU Y prepared) stepRoomsY replyOnTrials
  -- one threshold
  let Hq : RateThreshold m := ⟨Hp.comparisons ++ Hs.comparisons⟩
  have commonQ : CommonFar Y.serving.actual Hq := (paid none).common.append commonS
  have toP : ∀ i x, Hq.Ready (Y.serving.actual.test i).path x → Hp.Ready (Y.serving.actual.test i).path x :=
    fun i x h => ((RateThreshold.ready_append Hp Hs).mp h).1
  have toS : ∀ i x, Hq.Ready (Y.serving.actual.test i).path x → Hs.Ready (Y.serving.actual.test i).path x :=
    fun i x h => ((RateThreshold.ready_append Hp Hs).mp h).2
  have paid' (s : Option (Fin m)) :
      WindowAtlasPaid (contextSymbols S) (memberAtlas (operand (index p)) s) (memberClean (X.clean (index p)) s)
        Y ((M.oldItems J).all (items (index p))) Ns Hq κ K pp Mf K₀ p₀ next := by
    exact ((paid s).mono commonQ toP).onCoreWithRoot useCentral s
  have steps' (s : Option (Fin m)) (sign : Bool) (j : Fin m) (nx : Y.Index → Bool → Fin m → Tag)
      (hf : ∀ i (h : j.val + 1 < m), nx i sign j = Y.old i sign ⟨j.val + 1, h⟩)
      (Z : Finset (Source m q × FlagExponent m)) (β' : ℝ)
      (asked : ∀ y ∈ Z, Source.At (j.val + 1) y.1 →
        y.2 ∈ readLabels (contextSymbols S) (memberAtlas (operand (index p)) s) (memberClean (X.clean (index p)) s) sign y.1 j.val →
        OldStepAsked finiteAsk (index p) equation (memberSymbolAsk (M.β J) (M.oldItems J) (items (index p))) s y.1
          ⟨sign, j, prefixOf j.castSucc y.2, β'⟩) :
      PointStepsRead (contextSymbols S) (memberAtlas (operand (index p)) s) (memberClean (X.clean (index p)) s)
        Y.serving.actual Y.trials.point Y.trialOwner Y.old nx sign j Z β' Ns Hs Ks (Set.range Y.trials.input) := by
    have oldStep := steps s sign j nx hf Z β' (fun y mem active label => asked y mem active (by
      obtain ⟨source, ν⟩ := y
      cases s <;> cases source <;> exact label))
    exact oldStep.onCoreWithRoot useCentral s
  -- the steps which the nodes read are asked
  obtain ⟨owners, eqs, itemsB, itemsT⟩ := member_asks (symbols := contextSymbols S) (C := (operand (index p)))
    (clean := X.clean (index p)) (e := index p) (equation := equation) (ctx := ctx) (symbolSet := symbolSet) (β := M.β J)
    (O := M.oldItems J) (free := free) (band := band) (Wi := items (index p)) (d := Ns) (room := concentricRoom (Fin.append b u) one_pos)
    (W := finiteAsk) (fun x => DemandsIn.refl (finiteAsk x))
  -- the nodes of the bands
  have weightJ (i : MemberNode m) : 24 * (κ + 1) / δJ i ≤ c.minimumSideWeight := by
    have h1 : 24 * (κ + 1) / δJ i ≤ wJ' i := div_le_div_of_nonneg_right (by linarith) (δJ0 i).le
    have h2 : wJ' i ≤ ∑ i, wJ' i := Finset.single_le_sum (fun i _ => wJ0 i) (Finset.mem_univ i)
    have h3 : sideS ≤ max side₀ sideS := le_max_right _ _
    have h4 := follows.side_le
    change ∑ i, wJ' i + ∑ tr ∈ (items (index p)).transitions.toFinset, ∑ i, wT' tr i ≤ max side₀ sideS at h3
    linarith
  have weightT (tr : TransitionRequest m) (htr : tr ∈ (items (index p)).transitions) (i : MemberNode m) :
      24 * (κ + 1) / δT tr i ≤ c.minimumSideWeight := by
    have h1 : 24 * (κ + 1) / δT tr i ≤ wT' tr i := div_le_div_of_nonneg_right (by linarith) (δT0 tr i).le
    have h2 : wT' tr i ≤ ∑ i, wT' tr i := Finset.single_le_sum (fun i _ => wT0 tr i) (Finset.mem_univ i)
    have h2' : ∑ i, wT' tr i ≤ ∑ tr ∈ (items (index p)).transitions.toFinset, ∑ i, wT' tr i :=
      Finset.single_le_sum (f := fun tr => ∑ i, wT' tr i) (fun tr _ => Finset.sum_nonneg fun i _ => wT0 tr i)
        (List.mem_toFinset.mpr htr)
    have h3 : sideS ≤ max side₀ sideS := le_max_right _ _
    have h4 := follows.side_le
    change ∑ i, wJ' i + ∑ tr ∈ (items (index p)).transitions.toFinset, ∑ i, wT' tr i ≤ max side₀ sideS at h3
    linarith
  obtain ⟨bandsJ, bandsT⟩ := Y.member_bands (C := (operand (index p))) (clean := X.clean (index p)) (β := M.β J)
    (extras := M.extras J) (gain := M.gain) (c₀ := M.c₀) (t := (M.oldItems J).all (items (index p))) (d := Ns) (H := Hq) (K := Ks)
    (keptJ := M.keptJ) (kept := M.kept) (XJ := XJ) (Xd := Xd) (Wi := items (index p)) (W := finiteAsk)
    (x := index p) (equation := equation) (symbolAsk := memberSymbolAsk (M.β J) (M.oldItems J) (items (index p)))
    (fun i => bandJ Y hJ i) (fun tr htr => fun i => bandT tr Y (hT tr htr) i)
    (fun s sign j nx hf Z β' asked => (steps' s sign j nx hf Z β' asked).mono_threshold toS) M.joins_subset
    (fun tr htr => M.transition_subset htr) owners eqs (fun i o ho => itemsB i o (M.keptJ_base ho))
    (fun tr htr s o ho => itemsT tr htr s o (M.kept_transition tr ho)) weightJ weightT (paid' none).follows
  -- the estimates of the member
  obtain ⟨M', termB⟩ := terminalBounded_of_fits (fitsC p)
  obtain ⟨Hg, commonG, germsG⟩ := germs (items (index p)) lists A rooms carries (seed p) (fun h => seedMarks h p)
  -- The context radius of each part covers every raw coefficient of that part.
  have overZ : ∀ s, LeavesOver (contextSymbols S) (memberAtlas (operand (index p)) s) (memberClean (X.clean (index p)) s)
      (rawLabels ((M.oldItems J).all (items (index p)))) Zc := by
    intro s x hx sign _
    obtain ⟨src, ν⟩ := x
    have raw : OldItem.raw src ν ∈ (M.oldItems J).all (items (index p)) := raw_mem_of_mem_rawLabels hx
    obtain ⟨Pt, hPt, hraw⟩ := exists_part_of_mem_all raw
    obtain ⟨ρs, hρ, ballIn⟩ := rawRooms Pt.1 Pt.2
    exact (symbolBall Pt hPt ρs hρ).trans (ballIn s src sign ν hraw)
  let last : ι → Bool → G.Lift := fun _ _ => X.tag
  have terminal (i : ι) := terminalCovered_of_leaf_rooms X.room X.path (operand (index p))
    (X.clean (index p)) (X.positive (index p)) (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists
    ((A.withItems (items (index p))).test i) (last i)
    (mainLabelsOf X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
      (X.marks (index p)) X.tag X.direction lists (c.withItems (items (index p))))
    (backLabelsOf X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
      (X.marks (index p)) X.tag X.direction lists (c.withItems (items (index p))))
    Hg rules M.c0 η'0 regular' (overZ none) (fun l => overZ (some l))
    (fun sign x hx => (marginZ sign x hx).2) roomZ (fun y hy => M.cover lists hy) (fun l y hy => M.cover_background lists l hy)
    (fun sign ν hy => (fitsC p).1 sign (PacketLabel.leaf m ν) rfl
      (newLabel_of_mainLabelsOf X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
        (X.marks (index p)) X.tag X.direction lists hy c.ordinary)) (fitsBackC p)
  obtain ⟨tl, lb⟩ := labelsOf_sets X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
    (X.marks (index p)) X.tag X.direction lists (c.withItems (items (index p)))
  have rootReads (s : Option (Fin m)) (i : ι) (sign : Bool) (j : Fin m) (first : j.val = 0)
      (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain) (ready : Hg.Ready (A.test i).path z.re) :
      RootReadAt (memberAtlas (operand (index p)) s) (A.test i) (V'.mark (A.test i).path.freeLog) sign j z := by
    cases s with
    | none =>
      cases mode : useCentral with
      | false => simpa only [mode, coreWithRoot_signed, memberAtlas] using mainRoot mode (items (index p)) Ns B a A rooms carries admitted i sign j first z hz
      | true =>
        simpa only [mode, coreWithRoot_central, memberAtlas, rootCore] using windowRootAtlas_read_of_first_marks
          (old (index p)).core.toPacketAtlas (Nat.zero_lt_of_lt (old (index p)).core.firstBand.isLt)
          (A.test i) (V'.mark (A.test i).path.freeLog) (firstMarks _) sign j first z hz
    | some l =>
      intro sheet _ _ _
      exact root_background_at_mark (C := (operand (index p))) (fun _ _ _ => rfl) (seed p i) hz
        ((germsG i sign j z hz ready).1.background l) sheet
  obtain ⟨Hm, commonm, marked, H', c', joinPrecision, Kread, commonH', c1,
      bandPositive, joinPositive, Kread0, prior, bounds, trans⟩ :=
    est lists Y (items (index p)) rules erased rooms low₁ low' firstMarks words tl lb paid' M.main_zero η0 η'0 regular regular'
      convexZ compactZ overZ marginZ boxZ roomZ bandsJ bandsT (fun y hy => M.cover lists hy) (fun l y hy => M.cover_background lists l hy)
      ((grow.mono (M.labels_subset lists) hg))
      (fun l => ((growB l).mono (M.back_labels_subset lists l) (hb l)))
      (flat Ns hf) termB (seed p) last commonG germsG commonG terminal rootReads ((closed p).cuts c)
      (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  let pread := min pp p₀
  let bandPrecision := min (pread / 2) fringe
  -- the reply of the member
  let E := solvedEvaluation X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p))
    (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists (seed p) last commonm marked
  have growthAt (Q : PacketRequest m n k b) (refines : Q.Refines (c.withItems (items (index p)))) :
      ∃ H, CommonFar (A.withItems (items (index p))) H ∧
        PacketLabelGrowthAt (A.withItems (items (index p))) E Q H (g' (index p) Q) := by
    let Q₀ := (growthItems Q).shapeRep
    let cleanItems := { Q₀ with normalizations := ∅, ordinaryDomainRequirements := [] }
    have asked := (refines_iff.mp refines).2
    have sub : DemandsIn Q (items (index p)) :=
      ⟨asked.labels, asked.words, asked.uses, asked.transitions, asked.normalizations, asked.named⟩
    have itemsSub : DemandsIn cleanItems (items (index p)) := growthItems_canonical_demands sub
    have lowOrder : M.growthOrder Q₀ ≤ Ns := (growthOrder Q sub).trans (le_max_right _ _)
    have under x : DemandsIn (M.need J equation ctx symbolSet free band Q₀ (M.growthOrder Q₀ + extraGrowth) x)
        ((working a).member x) := by
      have order : M.growthOrder Q₀ + extraGrowth ≤ Ns + Dw :=
        Nat.add_le_add lowOrder (le_max_right _ _)
      exact ((M.memberKept J equation ctx symbolSet free band).request_demandsIn itemsSub x order
        (concentricRoom (Fin.append b u) one_pos) (concentricRoom (Fin.append b u) one_pos)).trans (inW x)
    have reserve : levelGrowth ≤ m + 6 + Lv :=
      (le_max_right Lv₀ levelGrowth).trans (Nat.le_add_left _ _)
    let Hread : RateThreshold m := ⟨Hg.comparisons ++ Hm.comparisons⟩
    have split (i : ι) (x : ℝ) (ready : Hread.Ready (A.test i).path x) :
        Hg.Ready (A.test i).path x ∧ Hm.Ready (A.test i).path x :=
      (RateThreshold.ready_append Hg Hm).mp ready
    rw [growthPrice]
    exact M.member_growthAtOldControls useCentral J equation ctx growthTails roomIn Q refines (Y.limitJets (Nat.succ_le_succ lowOrder))
      replyOnTrials gShape atlasE Dc ctxCore under
      (fun part mem => controlsGrowth part.1 part.2 (partsOf_subset (M.oldItems J) itemsSub mem) _ lowOrder)
      (reserve.trans contains.jet) (reserve.trans contains.taylor) ((Nat.cast_le.mpr reserve).trans contains.side)
      rules erased rooms ((Nat.le_add_right _ _ : m + 3 ≤ m + 3 + 3).trans low₁)
      η0 regular firstMarks (commonG.append commonm)
      (fun i z hit => markedEvaluation_cover
        (sharpSeed X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p))
          (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists (seed p i))
        (last i) Hm (commonm.eventually_ready i) (marked i) ⟨hit.1, (split i z.re hit.2).2⟩)
      (fun i sign j z here ready => (germsG i sign j z here (split i z.re ready).1).1)
      (fun s i sign j first z here ready => rootReads s i sign j first z here (split i z.re ready).1)
  let work := c.withItems (items (index p))
  let tests := A.withItems (items (index p))
  have growthE (Q : PacketRequest m n k b) (refines : Q.Refines work) : PacketLabelGrowth tests E Q (g' (index p) Q) := by
    obtain ⟨H, common, paid⟩ := growthAt Q refines
    exact ⟨H, common.expressions, paid⟩
  obtain ⟨H₀, common₀, ordinaryGrowth⟩ := growthAt work (PacketRequest.refines_refl _)
  have nonneg : 0 ≤ g' (index p) work := by
    rw [growthPrice]
    exact (growthConstant_pos _ (zero_lt_one.trans_le (le_max_left _ _))).le
  have columnDemands : MemberColumnDemands (S := S) old (working a) g (index p) ctx equation
      (X.clean (index p)) ((M.oldItems J).all (items (index p))) Ns := by
    refine ⟨wordsx, ?_, ?_, ?_, r, R', Q, hR, ?_, labs⟩
    · exact (main_labels_asked (contextSymbols S) (operand (index p)) (X.clean (index p)) (index p)
        equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw)
        (concentricRoom (Fin.append b u) one_pos)).trans (inW (index p)).labels
    · intro l sign j α asked
      exact (inW (index p)).uses _ (back_uses_asked (contextSymbols S) (operand (index p))
        (X.clean (index p)) (index p) equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band
        (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos) l sign j α asked)
    · intro s r
      exact (equation_labels_asked (contextSymbols S) (operand (index p)) (X.clean (index p)) (index p)
        equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw)
        (concentricRoom (Fin.append b u) one_pos) s r).trans (inW (equation r)).labels
    · intro j i im p
      exact ⟨growthExtension_withCeilingOf (ext₀ _ _ _ _ _ _) W, guard₀ _ _ _ _ _ _,
        ref j i im p, sideN j i im p, words₀ _ _ _ _ _ _⟩
  let Hsheet : RateThreshold m := ⟨Y.far.comparisons ++ Hg.comparisons⟩
  have sheets (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (below : z ∈ usablePacketBand (A.test i) sign j) (high : 0 < signedHeight sign z)
      (ready : Hsheet.Ready (A.test i).path z.re) : Nonempty (MarkedColumnSheet Y i sign j z) := by
    obtain ⟨native, germ⟩ := (RateThreshold.ready_append Y.far Hg).mp ready
    have logs := solved_logarithm X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p))
      (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists M.logs
    exact Y.exists_marked_column_sheet erased (flagOfItems (seed p i)) logs
      (fun l => (germsG i sign j z below.1 germ).1.logarithm l) below high native
  obtain ⟨Hc₀, price, commonC₀, positive, quiet⟩ :=
    columns (items (index p)) Ns a onU columnDemands δ δ0 lists A rooms carries Y (seed p) prepared
      commonm (Y.common.append commonG) Kread pread Kread0 prior sheets
  obtain ⟨level, large⟩ := exists_ownSize_large A rooms 1
  let Hlarge := farThreshold m level
  let tailGate : RateThreshold m := ⟨Hm.comparisons ++ Hlarge.comparisons⟩
  let germGate : RateThreshold m := ⟨Hg.comparisons ++ tailGate.comparisons⟩
  let gate : RateThreshold m := ⟨Hc₀.comparisons ++ germGate.comparisons⟩
  have commonGate : CommonFar tests gate := commonC₀.append (commonG.append (commonm.append (farThreshold_common A level)))
  let times (i : ι) := {u : ℝ | u ∈ safe a c A i ∨ (A.test i).geometry.commonStart < u ∧ ForwardTarget A Hc₀ i u ∧
    GoodWindows (A.test i) c.collarWindowConstant (Icc (u - window c) (u + window c))
      (packetRealSourcePath (A.test i)) (good a δ (seed p i).lift) u}
  have split (i : ι) (x : ℝ) (h : gate.Ready (tests.test i).path x) :
      Hc₀.Ready (A.test i).path x ∧ Hg.Ready (A.test i).path x ∧ Hm.Ready (tests.test i).path x ∧ Hlarge.Ready (A.test i).path x := by
    obtain ⟨hc, rest⟩ := (RateThreshold.ready_append Hc₀ germGate).mp h
    obtain ⟨hg, rest⟩ := (RateThreshold.ready_append Hg tailGate).mp rest
    obtain ⟨hm, large⟩ := (RateThreshold.ready_append Hm Hlarge).mp rest
    exact ⟨hc, hg, hm, large⟩
  let Hc : RateThreshold m := ⟨gate.comparisons ++ H₀.comparisons⟩
  obtain ⟨commonC, safeAt⟩ := safeColumns_of_expensive_reads nonneg ordinaryGrowth commonGate common₀
    (fun i z hit => markedEvaluation_cover
      (sharpSeed X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p))
        (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists (seed p i))
      (last i) Hm (commonm.eventually_ready i) (marked i) ⟨hit.1, (split i z.re hit.2).2.2.1⟩)
    times (fun i u hu sign j z below ready pt off expensive => by
      obtain ⟨columnReady, germ, _, levelReady⟩ := split i z.re ready.2
      have paid := quiet i u hu sign j z below ⟨ready.1, columnReady⟩ pt off expensive
      exact column_growth_at_band_of_marked_reads (grow.mono (M.labels_subset lists) hg)
        (fun l => (growB l).mono (M.back_labels_subset lists l) (hb l)) lb words positive below
        (large i sign j z below.1 (farThreshold_ready levelReady)).1
        (V'.mark (A.test i).path.freeLog) (germsG i sign j z below.1 germ).1 (paid none) (fun l => paid (some l)))
  let Kc := max (2 * g' (index p) work) (growthConstant Ns (2 * price))
  have cutReady (i : ι) (u : ℝ) (h : Hc.Ready (A.test i).path u) : Hc₀.Ready (A.test i).path u := by
    exact (split i u ((RateThreshold.ready_append gate H₀).mp h).1).1
  let H : RateThreshold m := ⟨H'.comparisons ++ Hc.comparisons⟩
  have portions {i : ι} {t : ℝ} (h : H.Ready (A.test i).path t) :
      H'.Ready (A.test i).path t ∧ Hc.Ready (A.test i).path t := (RateThreshold.ready_append H' Hc).mp h
  have boundsH : MemberBounds E H c' bandPrecision joinPrecision :=
    bounds.monoWithPrecisions (fun _ _ h => (portions h).1) (zero_le_one.trans c1) le_rfl le_rfl le_rfl
  have transH : PointTransitions (A.withItems (items (index p))) E H 1 ((closed p).cuts c) :=
    (trans 1 le_rfl).mono (fun _ _ h => (portions h).1) le_rfl
  obtain ⟨Mr, rulesM⟩ := exists_solvedEvaluation_rules X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p))
    (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists (c.withItems (items (index p)))
  have replyAt : MemberReplyWithinAt
      (W := (⟨c, fun p => items (index p)⟩ : ListRequest m n k (w + 1) b)) A
      (fun p => (X.withOperandRoot useCentral).atom listsF (index p)) (fun p => (closed p).cuts c)
      seed (fun p => g' (index p)) (good a δ) (safe a c A) (window c) p E H c' bandPrecision joinPrecision Mr Kc () :=
    ⟨
    fun i => rfl,
    fun i cc word z _ hz => solvedEvaluation_cutoff X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p))
      (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists (seed p) last commonm marked i cc word hz,
    commonH'.append commonC, zero_le_one.trans c1, bandPositive, boundsH, transH,
    fun i => solvedEvaluation_live X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
      (X.marks (index p)) X.tag X.direction lists (seed p) last commonm marked i (),
    fun i cc z hz w hw => rulesM (seed p) last commonm marked i cc z hz w hw, growthE,
    fun i u start hit good => SafeColumn.mono (safeAt i u (Or.inr ⟨start, ⟨hit.1, hit.2.1, cutReady i u (portions hit.2.2).2⟩, good⟩))
      (fun _ h => (portions h).2) le_rfl,
    fun i u oldSafe => SafeColumn.mono (safeAt i u (Or.inl oldSafe)) (fun _ h => (portions h).2) le_rfl⟩
  by_cases positive : 0 < sourceFloor
  · rw [ite_eq_left positive]
    have bandLe : bandFloor ≤ bandPrecision :=
      min_le_min (div_le_div_of_nonneg_right (min_le_min (floorLe positive).1 (floorLe positive).2) (by norm_num)) le_rfl
    exact ⟨E, H, c', bandPrecision, joinPrecision, Mr, Kc, (), bandLe, joinPositive, replyAt⟩
  · rw [ite_eq_right positive]
    exact MemberReplyWithinWithPrecisions.toMemberReplyWithin _ _ _ _ _ _ (floor := bandPrecision)
      ⟨E, H, c', bandPrecision, joinPrecision, Mr, Kc, (), le_rfl, joinPositive, replyAt⟩

/-- The finite old demands and the depth are fixed before the
numerical trial plan of the selected working class.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,795–812,1018–1105`.
-/
theorem memberPayPlanWithRoot (ρ : ℝ) (window : PacketRequest m n k b → ℝ)
    (marked : Prop)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (growthPrice : ∀ Q, g' e Q = M.growthPrice J equation ctx (M.paidSymbolSet J)
      (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) g (M.growthTails J).growthRequest Q)
    -- the sheets of the graph
    (rules : GraphRules G) (erased : ∀ φ sign j, G.erase (V'.mark φ sign j) = V.mark φ sign j)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    -- the equation members and the context member
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    -- the regularity of the equations
    {η η' : ℝ} (η0 : 0 < η) (η'0 : 0 ≤ η') (regular : RegularBelow S J M.c₀ η)
    (regular' : RegularBelow S (limitJacobian P) M.c₀ η')
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ Metric.closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    :
    ∀ items : Fin v → PacketRequest m n k b,
      ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ) (d : ℕ),
        (∀ x, (M.memberKept J equation ctx (M.paidSymbolSet J)
          (M.paidSymbolSet_free J) (M.paidSymbolSet_band J)).Holds (items e) x (need x)) ∧
        ∀ (fittedRooms : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → Set (ComplexSpace n))
    (orders : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → ℕ)
    (settled : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → PacketRequest m n k b → Prop)
    (Admitted : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop)
    (Preparation : (Wi : PacketRequest m n k b) → (a : A₀.Answer) → (d : ℕ) →
      {c : PacketRequest m n k b} → {ι : Type} → {A : ControlledPacketTests F b c ι} →
      WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1) → Prop)
    (serves : ∀ (Wi : PacketRequest m n k b) (d B : ℕ) (a : A₀.Answer), A₀.On a univ →
      (A₀.working a).controls.jetOrder ≤ B → (A₀.working a).controls.taylorOrder ≤ B →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b, TrialControls G (fittedRooms Wi d B a) (A₀.working a).controls side (orders Wi d B a) c → settled Wi d B a c →
        ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → Admitted Wi d B a A →
        ∃ Y : WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1), Preparation Wi a d Y)
    (oldReply : ∀ (Wi : PacketRequest m n k b) (a : A₀.Answer) (d : ℕ) {c : PacketRequest m n k b} {ι : Type}
      {A : ControlledPacketTests F b c ι},
      ∀ Y : WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1),
        Preparation Wi a d Y → A₀.RepliesOnTrials a Y.serving.actual)
    (mainRoot : useCentral = false → ∀ (Wi : PacketRequest m n k b) (d B : ℕ) (a : A₀.Answer) {c : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b c ι),
      A.InAngularRooms → V'.carrier.Carries A → Admitted Wi d B a A →
      ∀ i sign (j : Fin m), j.val = 0 → ∀ z ∈ ((A.test i).geometry.room sign j).domain,
        RootReadAt (old e).core.toPacketAtlas (A.test i) (V'.mark (A.test i).path.freeLog) sign j z)
    -- the cleaned steps and the coefficient rooms of the last band on the trials
    (trimmed : ∀ (Wi : PacketRequest m n k b) (d : ℕ) (a : A₀.Answer), A₀.On a univ → ∀ {c : PacketRequest m n k b} {ι : Type}
      {A : ControlledPacketTests F b c ι} (Y : WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1)), Preparation Wi a d Y →
      ∃ (H₀ : RateThreshold m) (K₀ : ℝ), CommonFar Y.serving.actual H₀ ∧
        ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
          TrimmedAt (memberClean (X.clean e) s) j src (prefixOf j.castSucc ν) →
          (∃ a ∈ (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) src).tree.children sign j
            (prefixOf j.castSucc ν), a < 0) →
          OldStepAsked (M.need J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J)
            (M.paidSymbolSet_band J) Wi d) e equation (memberSymbolAsk (M.β J) (M.oldItems J) Wi) s src
            ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
          ∃ next' : Y.Index → Bool → Fin m → Tag, (∀ i (h : j.val + 1 < m), next' i sign j = Y.old i sign ⟨j.val + 1, h⟩) ∧
            StepsPaidAt Y.serving.actual Y.trials.point Y.trialOwner Y.old next' (fun sign j => S.context.logarithm sign j j)
              (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) src) true [⟨sign, j, prefixOf j.castSucc ν, β⟩] d H₀ K₀)
    (graphNear : ∀ Wi d B a, ∀ t ∈ fittedRooms Wi d B a, t ∈ G.ordinary.complexDomain →
      G.ordinary.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ)
    -- the same germs at the seeds and at the marks
    (germs : ∀ (Wi : PacketRequest m n k b) (lists : ItemDomainLists m n b) {c : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
      ∀ seed : ∀ i, PacketFlagEvaluation (SC lists) ((A.withItems Wi).test i),
      (marked → ∀ i, (seed i).lift = V'.mark (A.test i).path.freeLog) → ∃ Hg : RateThreshold m, CommonFar A Hg ∧
        ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → Hg.Ready (A.test i).path z.re →
          SameGerms (SC lists) sign j ((seed i).lift sign j) (V'.mark (A.test i).path.freeLog sign j) ((A.test i).input z) ∧
            SameGerms (SC lists) sign j (V'.mark (A.test i).path.freeLog sign j) ((seed i).lift sign j) ((A.test i).input z))
    -- only the separate old column reads that exceed the owning scale
    (columns : ∀ (Wi : PacketRequest m n k b) (d : ℕ) (a : A₀.Answer), A₀.On a univ →
      MemberColumnDemands (S := S) old (A₀.working a) g e ctx equation (X.clean e) ((M.oldItems J).all Wi) d →
      ∀ δ : ℝ, 0 < δ → ∀ (lists : ItemDomainLists m n b) {c : PacketRequest m n k b}
      {ι : Type} (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
      ∀ (Y : WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1))
        (seed : ∀ i, PacketFlagEvaluation (SC lists) ((A.withItems Wi).test i)), Preparation Wi a d Y →
        ∀ {Hp Hs : RateThreshold m}, CommonFar A Hp → CommonFar A Hs →
      ∀ K p : ℝ, 0 ≤ K →
      (∀ s, BandsRead (memberAtlas (operand e) s) (memberClean (X.clean e) s) A
        (fun i => V'.mark (A.test i).path.freeLog) ((M.oldItems J).all Wi) d Hp M.c₀ K (bandSize A K) (bandMass A K p)) →
      (∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → Hs.Ready (A.test i).path z.re →
        Nonempty (MarkedColumnSheet Y i sign j z)) →
      ∃ (Hc : RateThreshold m) (Kc : ℝ), CommonFar A Hc ∧ 0 < Kc ∧
        ∀ i (u : ℝ), (u ∈ OldSafe a c A i ∨ (A.test i).geometry.commonStart < u ∧ ForwardTarget A Hc i u ∧
          GoodWindows (A.test i) c.collarWindowConstant (Icc (u - window c) (u + window c))
            (packetRealSourcePath (A.test i)) (solvedGood A₀ branch a δ (seed i).lift) u) →
          ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow Hc z.re →
            Hilbert16.OwningSymbols.ColumnPoint (A.test i) u sign j z → z ∉ ((A.test i).geometry.room sign j).fringe →
            (((A.test i).geometry.determination sign j).scale j z).re < (A.test i).path.enteringExceptional j →
            ∀ s, QuietReadAt (memberAtlas (operand e) s) (memberClean (X.clean e) s) (A.test i)
              (V'.mark (A.test i).path.freeLog) ((M.oldItems J).all Wi) d M.c₀ Kc sign j z),
          MemberPaysAtControlsFor (G := G) A₀ V' branch g' OldSafe (X.withOperandRoot useCentral).atom e window
            items need level powers d fittedRooms orders settled Admitted marked := by
  classical
  let symbolSet := M.paidSymbolSet J
  have free := M.paidSymbolSet_free J
  have band := M.paidSymbolSet_band J
  have gCeiling (Q Q' : PacketRequest m (n + q) k (Fin.append b u)) (same : Q.SameBeforeCeiling Q') :
      g ctx Q = g ctx Q' :=
    gShape ctx Q Q' ⟨same.labels.symm, same.domainUses.symm, same.transitions.symm, same.derivatives.symm⟩
  have tails := M.paidTails J
  have symbolRooms (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) :=
    symbolRooms_withSymbolRadius (contextSymbols S) (operand e) (nodeBudgets (M.β J))
      (tailSymbolSet (contextSymbols S) (operand e) (X.clean e) (nodeBudgets (M.β J))) (X.clean e) T bands
  have rawRooms (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) :=
    rawRooms_withSymbolRadius (contextSymbols S) (operand e) (nodeBudgets (M.β J))
      (tailSymbolSet (contextSymbols S) (operand e) (X.clean e) (nodeBudgets (M.β J))) T bands
  let growthTails := M.growthTails J
  intro items
  -- the items of the member, their longest word, the demands and the nodes
  let N : ℕ := (items e).derivatives.sup List.length
  have words : ∀ w ∈ (items e).derivatives, w.length ≤ N := fun w hw => Finset.le_sup (f := List.length) hw
  obtain ⟨XJ, Xd, wJ, wX, est⟩ := window_sheet_member_estimates_at_lists X.room X.path (operand e) (X.clean e) (X.positive e)
    (X.inside e) (X.marks e) X.tag X.direction M.logs M.backAtlas M.gain0 M.c0 M.low N
  obtain ⟨NnJ, δJ, αJ, δJ0, bandJ⟩ := (window_member_nodes_at (G := G) (operand e) (X.clean e) J M.c0 M.gain0 M.lt M.p1 M.least) M.keptJ XJ wJ
  choose NnT δT αT δT0 bandT using fun tr => (window_member_nodes_at (G := G) (operand e) (X.clean e) J M.c0 M.gain0 M.lt M.p1 M.least) (M.kept tr) (Xd tr) (wX tr)
  -- the growth of the labels and of the backgrounds
  obtain ⟨Ng, grow⟩ := M.labelItems.choose_spec.2 (mainLabelsOf X.room X.path (operand e) (X.clean e) (X.positive e) (X.inside e)
    (X.marks e) X.tag X.direction ItemDomainLists.empty (items e)) N
  choose Nb growB using fun l => (M.backItems l).choose_spec.2 (backLabelsOf X.room X.path (operand e) (X.clean e) (X.positive e)
    (X.inside e) (X.marks e) X.tag X.direction ItemDomainLists.empty (items e)) N
  obtain ⟨Nf, flat⟩ := exists_flat_growth_ge X.room X.path (operand e) (X.clean e) (X.positive e) (X.inside e) (X.marks e) X.tag
    X.direction ItemDomainLists.empty M.c0 N
  -- the order of the sheets
  let NT : ℕ := (items e).transitions.foldr (fun tr acc => max (NnT tr) acc) 0
  obtain ⟨Ngrowth, growthOrder⟩ := M.exists_growthOrder_below (items e)
  let Nnodes : ℕ := max (max NnJ NT) (max (max Ng (Finset.univ.sup Nb)) Nf)
  let Ns : ℕ := max Nnodes Ngrowth
  have nodeOrder : Nnodes ≤ Ns := le_max_left _ _
  have hJ : NnJ ≤ Ns := (le_max_of_le_left (le_max_left _ _) : NnJ ≤ Nnodes).trans nodeOrder
  have hT (tr : TransitionRequest m) (htr : tr ∈ (items e).transitions) : NnT tr ≤ Ns :=
    (le_foldr_max NnT _ tr htr).trans ((le_max_of_le_left (le_max_right _ _) : NT ≤ Nnodes).trans nodeOrder)
  have hg : Ng ≤ Ns := (show Ng ≤ Nnodes from le_max_of_le_right (le_max_of_le_left (le_max_left _ _))).trans nodeOrder
  have hb (l : Fin m) : Nb l ≤ Ns :=
    (Finset.le_sup (Finset.mem_univ l)).trans
      ((le_max_of_le_right (le_max_of_le_left (le_max_right _ _)) : Finset.univ.sup Nb ≤ Nnodes).trans nodeOrder)
  have hf : Nf ≤ Ns := (show Nf ≤ Nnodes from le_max_of_le_right (le_max_right _ _)).trans nodeOrder
  obtain ⟨extraGrowth, levelGrowth, controlsGrowth⟩ := growthTails.exists_control_bounds (items e) Ns (g ctx)
  -- the tail requests of the owning symbols fixed for the parts of the old items, their words and orders, and their side needs
  let parts := partsOf (M.oldItems J) (items e)
  let r : ℕ := parts.length
  let sym (j : Fin m) (i : Fin q) (im : Bool) := contextSymbols S j (unknownDerivativeSlot n k i im)
  choose R₀ Q₀ hR₀ hQ₀ ext₀ guard₀ joins₀ words₀ labels₀ asks₀ keptR keptQ using tails
  let DR (y : Fin r × Fin m × Fin q × Bool) := (sym y.2.1 y.2.2.1 y.2.2.2).demand
    (R₀ (parts.get y.1).1 (parts.get y.1).2 Ns y.2.1 y.2.2.1 y.2.2.2) (hR₀ _ _ _ _ _ _)
  let DQ (y : Fin r × Fin m × Fin q × Bool) := (sym y.2.1 y.2.2.1 y.2.2.2).demand
    (Q₀ (parts.get y.1).1 (parts.get y.1).2 Ns y.2.1 y.2.2.1 y.2.2.2) (hQ₀ _ _ _ _ _ _)
  obtain ⟨Dw₀, hDw₀⟩ : ∃ D : ℕ, ∀ y : Fin r × Fin m × Fin q × Bool,
      (DR y).derivatives.sup List.length + (DQ y).derivatives.sup List.length ≤ D :=
    ⟨_, fun y => Finset.le_sup (f := fun y => (DR y).derivatives.sup List.length + (DQ y).derivatives.sup List.length)
      (Finset.mem_univ y)⟩
  obtain ⟨Lv₀, hLv₀⟩ : ∃ L : ℕ, ∀ y : Fin r × Fin m × Fin q × Bool, ⌈(sym y.2.1 y.2.2.1 y.2.2.2).sideNeed
      (R₀ (parts.get y.1).1 (parts.get y.1).2 Ns y.2.1 y.2.2.1 y.2.2.2) (g ctx (DR y))⌉₊ + (DR y).jetOrder + (DR y).taylorOrder +
      (DQ y).jetOrder + (DQ y).taylorOrder ≤ L :=
    ⟨_, fun y => Finset.le_sup (f := fun y => ⌈(sym y.2.1 y.2.2.1 y.2.2.2).sideNeed
      (R₀ (parts.get y.1).1 (parts.get y.1).2 Ns y.2.1 y.2.2.1 y.2.2.2) (g ctx (DR y))⌉₊ + (DR y).jetOrder + (DR y).taylorOrder +
      (DQ y).jetOrder + (DQ y).taylorOrder) (Finset.mem_univ y)⟩
  let Dw := max Dw₀ extraGrowth
  let Lv := max Lv₀ levelGrowth
  have hDw y := (hDw₀ y).trans (show Dw₀ ≤ Dw from le_max_left _ _)
  have hLv y := (hLv₀ y).trans (show Lv₀ ≤ Lv from le_max_left _ _)
  refine ⟨M.need J equation ctx symbolSet free band (items e) (Ns + Dw), m + 6 + Lv, [], Ns,
    fun x => MemberKept.holds_request _ _ _ _ x,
    fun fittedRooms orders settled Admitted Preparation serves oldReply mainRoot trimmed graphNear germs columns B a onU contains orderJ orderT => ?_⟩
  -- the old answer
  have inW (x : Fin v) : DemandsIn (M.need J equation ctx symbolSet free band (items e) (Ns + Dw) x) ((A₀.working a).member x) := by
    have h := contains.demands x (mem_univ x)
    exact ⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩
  -- the tail requests at the controls of the context member, whose closed room lies in its named neighbourhoods
  let W := (A₀.working a).member ctx
  have roomIn : RoomInRequirements W := (A₀.fits a ctx (A₀.on_subset a univ {ctx} (subset_univ _) onU)).2.2
  let R' (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) := withCeilingOf (R₀ (parts.get p).1 (parts.get p).2 Ns j i im) W
  let Q (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) := withCeilingOf (Q₀ (parts.get p).1 (parts.get p).2 Ns j i im) W
  have hR (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) : TailRequest j (R' j i im p) := tailRequest_withCeilingOf W (hR₀ _ _ _ _ _ _)
  have hQ (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) : TailRequest j (Q j i im p) := tailRequest_withCeilingOf W (hQ₀ _ _ _ _ _ _)
  have symIn (p : Fin r) := symbols_in (contextSymbols S) (operand e) (X.clean e) e equation ctx symbolSet (nodeBudgets (M.β J))
    (M.oldItems J) free band (items e) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos) (List.mem_iff_get.mpr ⟨p, rfl⟩)
  have wordsD (y : Fin r × Fin m × Fin q × Bool) : (DR y).derivatives ⊆ (M.need J equation ctx symbolSet free band (items e) (Ns + Dw) ctx).derivatives ∧
      (DQ y).derivatives ⊆ (M.need J equation ctx symbolSet free band (items e) (Ns + Dw) ctx).derivatives := by
    have hy := hDw y
    refine ⟨fun w hw => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr ?_, fun w hw => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr ?_⟩
    · have := Finset.le_sup (f := List.length) hw
      omega
    · have := Finset.le_sup (f := List.length) hw
      omega
  have jetW : m + 6 + Lv ≤ W.jetOrder := contains.jet
  have taylorW : m + 6 + Lv ≤ W.taylorOrder := contains.taylor
  have ref (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) : ((sym j i im).demand (R' j i im p) (hR j i im p)).Refines W := by
    have kept := keptR (parts.get p).1 (parts.get p).2 Ns j i im
    have o := hLv (p, j, i, im)
    obtain ⟨smaller, larger⟩ := kept.room_in (symIn p) (inW ctx) roomIn
    refine symbol_refines_withCeilingOf (sym j i im) (retainedSymbols_ceilingRead S.context S.contextData j _) (hR₀ _ _ _ _ _ _)
      ((kept.demandsIn (symIn p) (wordsD (p, j, i, im)).1).trans (inW ctx)) ?_ ?_ ?_ smaller larger
    · rw [joins₀]
      exact Finset.empty_subset _
    · exact le_trans (by omega : (DR (p, j, i, im)).jetOrder ≤ m + 6 + Lv) jetW
    · exact le_trans (by omega : (DR (p, j, i, im)).taylorOrder ≤ m + 6 + Lv) taylorW
  have ref' (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) : ((sym j i im).demand (Q j i im p) (hQ j i im p)).Refines W := by
    have kept := keptQ (parts.get p).1 (parts.get p).2 Ns j i im
    have o := hLv (p, j, i, im)
    obtain ⟨smaller, larger⟩ := kept.room_in (symIn p) (inW ctx) roomIn
    refine symbol_refines_withCeilingOf (sym j i im) (retainedSymbols_ceilingRead S.context S.contextData j _) (hQ₀ _ _ _ _ _ _)
      ((kept.demandsIn (symIn p) (wordsD (p, j, i, im)).2).trans (inW ctx)) ?_ ?_ ?_ smaller larger
    · rw [← (ext₀ _ _ _ _ _ _).retainedJoins, joins₀]
      exact Finset.empty_subset _
    · exact le_trans (by omega : (DQ (p, j, i, im)).jetOrder ≤ m + 6 + Lv) jetW
    · exact le_trans (by omega : (DQ (p, j, i, im)).taylorOrder ≤ m + 6 + Lv) taylorW
  have sideN (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) : (sym j i im).sideNeed (R' j i im p)
      (g ctx ((sym j i im).demand (R' j i im p) (hR j i im p))) ≤ (R' j i im p).minimumSideWeight := by
    have same := sameBeforeCeiling_withCeilingOf (R₀ (parts.get p).1 (parts.get p).2 Ns j i im) W
    have dsame := retainedSymbols_ceilingRead S.context S.contextData j (unknownDerivativeSlot n k i im) _ _ (hR₀ _ _ _ _ _ _)
      (hR j i im p) same
    have hK : g ctx ((sym j i im).demand (R' j i im p) (hR j i im p)) = g ctx (DR (p, j, i, im)) := (gCeiling _ _ dsame).symm
    have hS : (sym j i im).sideNeed (R' j i im p) (g ctx (DR (p, j, i, im))) =
        (sym j i im).sideNeed (R₀ (parts.get p).1 (parts.get p).2 Ns j i im) (g ctx (DR (p, j, i, im))) :=
      (Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols_sideBeforeCeiling S.context S.contextData j (unknownDerivativeSlot n k i im) _ _ same _).symm
    rw [hK, hS]
    have o : ⌈(sym j i im).sideNeed (R₀ (parts.get p).1 (parts.get p).2 Ns j i im) (g ctx (DR (p, j, i, im)))⌉₊ +
        (DR (p, j, i, im)).jetOrder + (DR (p, j, i, im)).taylorOrder + (DQ (p, j, i, im)).jetOrder +
        (DQ (p, j, i, im)).taylorOrder ≤ Lv := hLv (p, j, i, im)
    have side : ((m + 6 + Lv : ℕ) : ℝ) ≤ W.minimumSideWeight := contains.side
    calc _ ≤ (⌈(sym j i im).sideNeed (R₀ (parts.get p).1 (parts.get p).2 Ns j i im) (g ctx (DR (p, j, i, im)))⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((m + 6 + Lv : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      _ ≤ W.minimumSideWeight := side
  have labs (s : Option (Fin m)) (j : Fin m) (i : Fin q) (im : Bool) :
      ∀ y ∈ itemLabels (contextSymbols S) (memberAtlas (operand e) s) (memberClean (X.clean e) s) ((M.oldItems J).all (items e))
        (.symbol j i im), ∃ p, y ∈ (Q j i im p).labels := by
    intro y hy
    obtain ⟨o, ho, hy⟩ := exists_mem_itemLabels hy
    obtain ⟨Pt, hP, hoP⟩ := exists_part_of_mem_all ho
    have hP' : Pt ∈ parts := hP
    obtain ⟨p, hp⟩ := List.mem_iff_get.mp hP'
    refine ⟨p, ?_⟩
    show y ∈ (Q₀ (parts.get p).1 (parts.get p).2 Ns j i im).labels
    rw [hp]
    exact labels₀ _ _ _ _ _ _ s (itemLabels_mono (Finset.singleton_subset_iff.mpr hoP) _ hy)
  have asks (j : Fin m) (i : Fin q) (im : Bool) :
      ∀ τ ∈ memberSymbolAsk (M.β J) (M.oldItems J) (items e) j i im, ∃ p, τ ∈ (R' j i im p).transitions := by
    intro τ hτ
    obtain ⟨Pt, hP, hτP⟩ := exists_part_of_mem_ask hτ
    have hP' : Pt ∈ parts := hP
    obtain ⟨p, hp⟩ := List.mem_iff_get.mp hP'
    refine ⟨p, ?_⟩
    show τ ∈ (R₀ (parts.get p).1 (parts.get p).2 Ns j i im).transitions
    rw [hp]
    exact asks₀ _ _ _ _ _ _ τ hτP
  let gE : Fin q → ℝ := fun r => |g (equation r) ((A₀.working a).member (equation r))|
  let gT : Fin m × Fin q × Bool × Fin r → ℝ := fun y =>
    |(sym y.1 y.2.1 y.2.2.1).growth (Q y.1 y.2.1 y.2.2.1 y.2.2.2)
      (g ctx ((sym y.1 y.2.1 y.2.2.1).demand (Q y.1 y.2.1 y.2.2.1 y.2.2.2) (hQ y.1 y.2.1 y.2.2.1 y.2.2.2)))|
  obtain ⟨κb, hκb⟩ : ∃ κb : ℝ, κb = |g e ((A₀.working a).member e)| + ∑ r, gE r + ∑ y, gT y := ⟨_, rfl⟩
  have sE : 0 ≤ ∑ r, gE r := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have sT : 0 ≤ ∑ y, gT y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have κb0 : 0 ≤ κb := by rw [hκb]; have := abs_nonneg (g e ((A₀.working a).member e)); linarith
  have boundx : |g e ((A₀.working a).member e)| ≤ κb := by rw [hκb]; linarith
  have boundE (r : Fin q) : |g (equation r) ((A₀.working a).member (equation r))| ≤ κb := by
    have := Finset.single_le_sum (f := gE) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
    rw [hκb]
    have := abs_nonneg (g e ((A₀.working a).member e))
    change gE r ≤ _
    linarith
  have boundT (j : Fin m) (i : Fin q) (im : Bool) (p : Fin r) : gT (j, i, im, p) ≤ κb := by
    have := Finset.single_le_sum (f := gT) (fun _ _ => abs_nonneg _) (Finset.mem_univ (j, i, im, p))
    rw [hκb]
    have := abs_nonneg (g e ((A₀.working a).member e))
    linarith
  -- the side weight and the jets
  obtain ⟨side₀, trial⟩ := serves (items e) Ns B a onU orderJ orderT
  let Kb : ℝ := (Nat.card (Option (Fin m)) : ℝ) * ((Nat.card (Source m q) : ℝ) * κb)
  have Kb0 : 0 ≤ Kb := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) κb0)
  let wJ' : MemberNode m → ℝ := fun i => 24 * (Kb + 1) / δJ i
  let wT' : TransitionRequest m → MemberNode m → ℝ := fun tr i => 24 * (Kb + 1) / δT tr i
  have wJ0 (i : MemberNode m) : 0 ≤ wJ' i := div_nonneg (by linarith) (δJ0 i).le
  have wT0 (tr : TransitionRequest m) (i : MemberNode m) : 0 ≤ wT' tr i := div_nonneg (by linarith) (δT0 tr i).le
  let sideS : ℝ := ∑ i, wJ' i + ∑ tr ∈ (items e).transitions.toFinset, ∑ i, wT' tr i
  have sJ0 : 0 ≤ ∑ i, wJ' i := Finset.sum_nonneg fun i _ => wJ0 i
  have sT0 : 0 ≤ ∑ tr ∈ (items e).transitions.toFinset, ∑ i, wT' tr i :=
    Finset.sum_nonneg fun tr _ => Finset.sum_nonneg fun i _ => wT0 tr i
  refine ⟨max side₀ sideS, fun c follows roomPaid listsF w index p hp closed ordinaryC fitsC fitsBackC ι A rooms carries admitted seed lifts seedMarks δ δ0 => ?_⟩
  subst hp
  let lists : ItemDomainLists m n b := listsF (index p)
  -- the sheet service over the family
  have trialC : TrialControls G (fittedRooms (items (index p)) Ns B a) (A₀.working a).controls side₀
      (orders (items (index p)) Ns B a) c :=
    { follows.toTrialControls with
      side_le := (le_max_left _ _).trans follows.side_le
      jets_le := (le_max_left _ _).trans follows.jets_le
      taylor_le := (le_max_left _ _).trans follows.taylor_le }
  obtain ⟨Y, prepared⟩ := trial c trialC roomPaid ι A rooms carries admitted
  have replyOnTrials : A₀.RepliesOnTrials a Y.serving.actual := oldReply (items (index p)) a Ns Y prepared
  have low₁ : m + 6 ≤ c.taylorOrder := (le_max_right _ _).trans follows.taylor_le
  have low' : m + 6 ≤ (A₀.working a).controls.taylorOrder := le_trans (Nat.le_add_right _ _) contains.taylor
  have wordsx (x : Fin v) : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ Ns →
      w ∈ ((A₀.working a).member x).derivatives :=
    fun w hw => (inW x).words (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr (hw.trans (Nat.le_add_right _ _)))
  -- what the old answer pays for the atlases
  obtain ⟨Hp, κ, K, pp, Mf, K₀, p₀, next, κle, paid⟩ := Y.exists_member_atlasPaid A₀ onU (x := index p) rfl
    M.backAtlas (t := (M.oldItems J).all (items (index p))) (d := Ns) le_rfl (fun r => M.equation_zero r) (PacketRequest.refines_refl _) boundx (wordsx _)
    ((main_labels_asked (contextSymbols S) (operand (index p)) (X.clean (index p)) (index p) equation ctx symbolSet
      (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos)).trans
      (inW (index p)).labels)
    (fun l sign j α h => (inW (index p)).uses _ (back_uses_asked (contextSymbols S) (operand (index p)) (X.clean (index p)) (index p)
      equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos)
      l sign j α h))
    atlasE (fun r => (A₀.working a).member (equation r)) (fun _ => PacketRequest.refines_refl _) (fun r => wordsx (equation r))
    (fun s r => (equation_labels_asked (contextSymbols S) (operand (index p)) (X.clean (index p)) (index p) equation ctx symbolSet
      (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos) s r).trans
      (inW (equation r)).labels)
    boundE Dc ctxCore
    (fun s j i im => ⟨r, R' j i im, Q j i im, hR j i im, hQ j i im, fun p => ⟨growthExtension_withCeilingOf (ext₀ _ _ _ _ _ _) W,
      guard₀ _ _ _ _ _ _, ref j i im p, ref' j i im p, sideN j i im p, words₀ _ _ _ _ _ _, boundT j i im p⟩, labs s j i im⟩) replyOnTrials
  -- the convex compact set of the terminal reads and the fitting rooms of the old members
  obtain ⟨Zc, convexZ, compactZ, germZ, subZ, radiusZ, boxZ, roomZ⟩ :=
    Y.exists_terminalReadRoom follows.toTrialControls ρ0 (graphNear _ _ _ _)
  have marginZ := fun sign w hw => limitMargin sign w (radiusZ hw)
  have fitsOld (x : Fin v) := (A₀.fits a x (A₀.on_subset a univ {x} (subset_univ _) onU)).1
  -- the leaf set lies in the balls of the radii of the symbols which the context member asks
  have symbolBall (Pt : Finset (OldItem m q) × List (Bool × Fin m)) (hPt : Pt ∈ partsOf (M.oldItems J) (items (index p)))
      (ρs : ℝ) (hρ : ρs ∈ (symbolSet Pt.1 Pt.2).radii) : Zc ⊆ Metric.ball (fun l => ((Fin.append b u l : ℝ) : ℂ)) ρs := by
    have named := (inW ctx).named _ ((symbols_in (contextSymbols S) (operand (index p)) (X.clean (index p)) (index p) equation ctx
      symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos)
      hPt).radii ρs hρ)
    exact subZ.trans (roomIn _ named (Metric.ball_mem_nhds _ ((symbolSet Pt.1 Pt.2).radii_pos ρs hρ)))
  -- the coefficient rooms of the children of the old steps of the main source and of the equations from the fitting rooms
  have stepRoomsY : ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
      OldStepAsked (fun y => (A₀.working a).member y) (index p) equation (memberSymbolAsk (M.β J) (M.oldItems J) (items (index p))) s
        src ⟨sign, j, prefixOf j.castSucc ν, β⟩ → j.val + 1 = m → ∀ y ∈ Set.range Y.trials.input,
      ∀ a' ∈ (packetAtlas (contextSymbols S) (memberAtlas (old (index p)).core s) src).tree.children sign j (prefixOf j.castSucc ν),
      a' < max 0 β + 1 → ∀ h : (PacketLabel.child j (prefixOf j.castSucc ν) a').1.val = m,
        (fun l => y (Fin.castAdd k l)) ∈ coefficientRoom (packetAtlas (contextSymbols S) (memberAtlas (old (index p)).core s) src) sign
          (castLeaf _ h) := by
    intro s sign j src ν β ask lastBand y hy a' ha' lt h
    have inZ : (fun l => y (Fin.castAdd k l)) ∈ Zc := by
      obtain ⟨i, rfl⟩ := hy
      have e : (fun l => Y.trials.input i (Fin.castAdd k l)) = ordinaryPart (n + q) k (Y.trials.input i) := by
        funext l
        simp only [ordinaryPart, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
      rw [e]
      exact boxZ i
    cases src with
    | main =>
      cases s with
      | none =>
        have fit := (fitsOld (index p)).1 sign (PacketLabel.child j (prefixOf j.castSucc ν) a') (Fin.ext h)
          (Or.inr (Or.inr ⟨⟨sign, j, prefixOf j.castSucc ν, β⟩, ask, List.not_mem_nil, a', lt, Or.inl ⟨rfl, ha', rfl⟩⟩))
        exact subset_coefficientRoom _ sign _ convexZ.isPreconnected germZ (subZ.trans fit) inZ
      | some l =>
        have background := (A₀.fits a (index p) (A₀.on_subset a univ {index p} (subset_univ _) onU)).2.1
        have fit := background l sign (PacketLabel.child j (prefixOf j.castSucc ν) a') (Fin.ext h)
          (Or.inr (Or.inr (Or.inl ⟨⟨sign, j, prefixOf j.castSucc ν, β⟩, ask.1, List.not_mem_nil, rfl, a', lt, ha', rfl⟩)))
        exact subset_coefficientRoom _ sign _ convexZ.isPreconnected germZ (subZ.trans fit) inZ
    | equation r =>
      have e : packetAtlas (contextSymbols S) (memberAtlas (old (index p)).core s) (.equation r) = (old (equation r)).core.toPacketAtlas :=
        (atlasE r).symm
      rw [e] at ha' ⊢
      have ask' : (⟨sign, j, prefixOf j.castSucc ν, β⟩ : TransitionRequest m) ∈ ((A₀.working a).member (equation r)).transitions := by
        cases s <;> exact ask
      have fit := (fitsOld (equation r)).1 sign (PacketLabel.child j (prefixOf j.castSucc ν) a') (Fin.ext h)
        (Or.inr (Or.inr ⟨⟨sign, j, prefixOf j.castSucc ν, β⟩, ask', List.not_mem_nil, a', lt, Or.inl ⟨rfl, ha', rfl⟩⟩))
      exact subset_coefficientRoom _ sign _ convexZ.isPreconnected germZ (subZ.trans fit) inZ
    | symbol j' i' im =>
      have ask' : (⟨sign, j, prefixOf j.castSucc ν, β⟩ : TransitionRequest m) ∈
          memberSymbolAsk (M.β J) (M.oldItems J) (items (index p)) j' i' im := by
        cases s <;> exact ask
      obtain ⟨Pt, hPt, hτ⟩ := exists_part_of_mem_ask ask'
      obtain ⟨ρs, hρ, ballIn⟩ := symbolRooms Pt.1 Pt.2
      exact (ballIn s j' i' im sign).2 j ν β hτ lastBand a' ha' lt h (symbolBall Pt hPt ρs hρ inZ)
  let finiteAsk := M.need J equation ctx symbolSet free band (items (index p)) Ns
  have within (x : Fin v) : DemandsIn (finiteAsk x) ((A₀.working a).member x) := by
    refine DemandsIn.trans ?_ (inW x)
    exact ⟨fun _ h => h, fun w hw => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr
      ((Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mp hw).trans (Nat.le_add_right _ _)),
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  -- what the old answer pays for the steps
  obtain ⟨Hs, Ks, commonS, steps⟩ := Y.exists_member_steps A₀ onU (x := index p) rfl M.backAtlas (wordsx _) atlasE
    (fun r => wordsx (equation r)) Dc ctxCore (symbolAsk := memberSymbolAsk (M.β J) (M.oldItems J) (items (index p)))
    (fun j i im => ⟨r, R' j i im, Q j i im, hR j i im, hQ j i im, fun p => ⟨growthExtension_withCeilingOf (ext₀ _ _ _ _ _ _) W,
      guard₀ _ _ _ _ _ _, ref j i im p, ref' j i im p, sideN j i im p, words₀ _ _ _ _ _ _⟩, asks j i im⟩)
    within (trimmed (items (index p)) Ns a onU Y prepared) stepRoomsY replyOnTrials
  -- one threshold
  let Hq : RateThreshold m := ⟨Hp.comparisons ++ Hs.comparisons⟩
  have commonQ : CommonFar Y.serving.actual Hq := (paid none).common.append commonS
  have toP : ∀ i x, Hq.Ready (Y.serving.actual.test i).path x → Hp.Ready (Y.serving.actual.test i).path x :=
    fun i x h => ((RateThreshold.ready_append Hp Hs).mp h).1
  have toS : ∀ i x, Hq.Ready (Y.serving.actual.test i).path x → Hs.Ready (Y.serving.actual.test i).path x :=
    fun i x h => ((RateThreshold.ready_append Hp Hs).mp h).2
  have paid' (s : Option (Fin m)) :
      WindowAtlasPaid (contextSymbols S) (memberAtlas (operand (index p)) s) (memberClean (X.clean (index p)) s)
        Y ((M.oldItems J).all (items (index p))) Ns Hq κ K pp Mf K₀ p₀ next := by
    exact ((paid s).mono commonQ toP).onCoreWithRoot useCentral s
  have steps' (s : Option (Fin m)) (sign : Bool) (j : Fin m) (nx : Y.Index → Bool → Fin m → Tag)
      (hf : ∀ i (h : j.val + 1 < m), nx i sign j = Y.old i sign ⟨j.val + 1, h⟩)
      (Z : Finset (Source m q × FlagExponent m)) (β' : ℝ)
      (asked : ∀ y ∈ Z, Source.At (j.val + 1) y.1 →
        y.2 ∈ readLabels (contextSymbols S) (memberAtlas (operand (index p)) s) (memberClean (X.clean (index p)) s) sign y.1 j.val →
        OldStepAsked finiteAsk (index p) equation (memberSymbolAsk (M.β J) (M.oldItems J) (items (index p))) s y.1
          ⟨sign, j, prefixOf j.castSucc y.2, β'⟩) :
      PointStepsRead (contextSymbols S) (memberAtlas (operand (index p)) s) (memberClean (X.clean (index p)) s)
        Y.serving.actual Y.trials.point Y.trialOwner Y.old nx sign j Z β' Ns Hs Ks (Set.range Y.trials.input) := by
    have oldStep := steps s sign j nx hf Z β' (fun y mem active label => asked y mem active (by
      obtain ⟨source, ν⟩ := y
      cases s <;> cases source <;> exact label))
    exact oldStep.onCoreWithRoot useCentral s
  -- the steps which the nodes read are asked
  obtain ⟨owners, eqs, itemsB, itemsT⟩ := member_asks (symbols := contextSymbols S) (C := (operand (index p)))
    (clean := X.clean (index p)) (e := index p) (equation := equation) (ctx := ctx) (symbolSet := symbolSet) (β := M.β J)
    (O := M.oldItems J) (free := free) (band := band) (Wi := items (index p)) (d := Ns) (room := concentricRoom (Fin.append b u) one_pos)
    (W := finiteAsk) (fun x => DemandsIn.refl (finiteAsk x))
  -- the nodes of the bands
  have weightJ (i : MemberNode m) : 24 * (κ + 1) / δJ i ≤ c.minimumSideWeight := by
    have h1 : 24 * (κ + 1) / δJ i ≤ wJ' i := div_le_div_of_nonneg_right (by linarith) (δJ0 i).le
    have h2 : wJ' i ≤ ∑ i, wJ' i := Finset.single_le_sum (fun i _ => wJ0 i) (Finset.mem_univ i)
    have h3 : sideS ≤ max side₀ sideS := le_max_right _ _
    have h4 := follows.side_le
    change ∑ i, wJ' i + ∑ tr ∈ (items (index p)).transitions.toFinset, ∑ i, wT' tr i ≤ max side₀ sideS at h3
    linarith
  have weightT (tr : TransitionRequest m) (htr : tr ∈ (items (index p)).transitions) (i : MemberNode m) :
      24 * (κ + 1) / δT tr i ≤ c.minimumSideWeight := by
    have h1 : 24 * (κ + 1) / δT tr i ≤ wT' tr i := div_le_div_of_nonneg_right (by linarith) (δT0 tr i).le
    have h2 : wT' tr i ≤ ∑ i, wT' tr i := Finset.single_le_sum (fun i _ => wT0 tr i) (Finset.mem_univ i)
    have h2' : ∑ i, wT' tr i ≤ ∑ tr ∈ (items (index p)).transitions.toFinset, ∑ i, wT' tr i :=
      Finset.single_le_sum (f := fun tr => ∑ i, wT' tr i) (fun tr _ => Finset.sum_nonneg fun i _ => wT0 tr i)
        (List.mem_toFinset.mpr htr)
    have h3 : sideS ≤ max side₀ sideS := le_max_right _ _
    have h4 := follows.side_le
    change ∑ i, wJ' i + ∑ tr ∈ (items (index p)).transitions.toFinset, ∑ i, wT' tr i ≤ max side₀ sideS at h3
    linarith
  obtain ⟨bandsJ, bandsT⟩ := Y.member_bands (C := (operand (index p))) (clean := X.clean (index p)) (β := M.β J)
    (extras := M.extras J) (gain := M.gain) (c₀ := M.c₀) (t := (M.oldItems J).all (items (index p))) (d := Ns) (H := Hq) (K := Ks)
    (keptJ := M.keptJ) (kept := M.kept) (XJ := XJ) (Xd := Xd) (Wi := items (index p)) (W := finiteAsk)
    (x := index p) (equation := equation) (symbolAsk := memberSymbolAsk (M.β J) (M.oldItems J) (items (index p)))
    (fun i => bandJ Y hJ i) (fun tr htr => fun i => bandT tr Y (hT tr htr) i)
    (fun s sign j nx hf Z β' asked => (steps' s sign j nx hf Z β' asked).mono_threshold toS) M.joins_subset
    (fun tr htr => M.transition_subset htr) owners eqs (fun i o ho => itemsB i o (M.keptJ_base ho))
    (fun tr htr s o ho => itemsT tr htr s o (M.kept_transition tr ho)) weightJ weightT (paid' none).follows
  -- the estimates of the member
  obtain ⟨M', termB⟩ := terminalBounded_of_fits (fitsC p)
  obtain ⟨Hg, commonG, germsG⟩ := germs (items (index p)) lists A rooms carries (seed p) (fun h => seedMarks h p)
  -- The context radius of each part covers every raw coefficient of that part.
  have overZ : ∀ s, LeavesOver (contextSymbols S) (memberAtlas (operand (index p)) s) (memberClean (X.clean (index p)) s)
      (rawLabels ((M.oldItems J).all (items (index p)))) Zc := by
    intro s x hx sign _
    obtain ⟨src, ν⟩ := x
    have raw : OldItem.raw src ν ∈ (M.oldItems J).all (items (index p)) := raw_mem_of_mem_rawLabels hx
    obtain ⟨Pt, hPt, hraw⟩ := exists_part_of_mem_all raw
    obtain ⟨ρs, hρ, ballIn⟩ := rawRooms Pt.1 Pt.2
    exact (symbolBall Pt hPt ρs hρ).trans (ballIn s src sign ν hraw)
  let last : ι → Bool → G.Lift := fun _ _ => X.tag
  have terminal (i : ι) := terminalCovered_of_leaf_rooms X.room X.path (operand (index p))
    (X.clean (index p)) (X.positive (index p)) (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists
    ((A.withItems (items (index p))).test i) (last i)
    (mainLabelsOf X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
      (X.marks (index p)) X.tag X.direction lists (c.withItems (items (index p))))
    (backLabelsOf X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
      (X.marks (index p)) X.tag X.direction lists (c.withItems (items (index p))))
    Hg rules M.c0 η'0 regular' (overZ none) (fun l => overZ (some l))
    (fun sign x hx => (marginZ sign x hx).2) roomZ (fun y hy => M.cover lists hy) (fun l y hy => M.cover_background lists l hy)
    (fun sign ν hy => (fitsC p).1 sign (PacketLabel.leaf m ν) rfl
      (newLabel_of_mainLabelsOf X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
        (X.marks (index p)) X.tag X.direction lists hy c.ordinary)) (fitsBackC p)
  obtain ⟨tl, lb⟩ := labelsOf_sets X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
    (X.marks (index p)) X.tag X.direction lists (c.withItems (items (index p)))
  have rootReads (s : Option (Fin m)) (i : ι) (sign : Bool) (j : Fin m) (first : j.val = 0)
      (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain) (ready : Hg.Ready (A.test i).path z.re) :
      RootReadAt (memberAtlas (operand (index p)) s) (A.test i) (V'.mark (A.test i).path.freeLog) sign j z := by
    cases s with
    | none =>
      cases mode : useCentral with
      | false => simpa only [mode, coreWithRoot_signed, memberAtlas] using mainRoot mode (items (index p)) Ns B a A rooms carries admitted i sign j first z hz
      | true =>
        simpa only [mode, coreWithRoot_central, memberAtlas, rootCore] using windowRootAtlas_read_of_first_marks
          (old (index p)).core.toPacketAtlas (Nat.zero_lt_of_lt (old (index p)).core.firstBand.isLt)
          (A.test i) (V'.mark (A.test i).path.freeLog) (firstMarks _) sign j first z hz
    | some l =>
      intro sheet _ _ _
      exact root_background_at_mark (C := (operand (index p))) (fun _ _ _ => rfl) (seed p i) hz
        ((germsG i sign j z hz ready).1.background l) sheet
  obtain ⟨Hm, commonm, marked, H', c', joinPrecision, Kread, commonH', c1,
      bandPositive, joinPositive, Kread0, prior, bounds, trans⟩ :=
    est lists Y (items (index p)) rules erased rooms low₁ low' firstMarks words tl lb paid' M.main_zero η0 η'0 regular regular'
      convexZ compactZ overZ marginZ boxZ roomZ bandsJ bandsT (fun y hy => M.cover lists hy) (fun l y hy => M.cover_background lists l hy)
      ((grow.mono (M.labels_subset lists) hg))
      (fun l => ((growB l).mono (M.back_labels_subset lists l) (hb l)))
      (flat Ns hf) termB (seed p) last commonG germsG commonG terminal rootReads ((closed p).cuts c)
      (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  let pread := min pp p₀
  let fringe := M.demands.choose_spec.choose_spec.2.choose
  let bandPrecision := min (pread / 2) fringe
  -- the reply of the member
  let E := solvedEvaluation X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p))
    (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists (seed p) last commonm marked
  have growthAt (Q : PacketRequest m n k b) (refines : Q.Refines (c.withItems (items (index p)))) :
      ∃ H, CommonFar (A.withItems (items (index p))) H ∧
        PacketLabelGrowthAt (A.withItems (items (index p))) E Q H (g' (index p) Q) := by
    let Q₀ := (growthItems Q).shapeRep
    let cleanItems := { Q₀ with normalizations := ∅, ordinaryDomainRequirements := [] }
    have asked := (refines_iff.mp refines).2
    have sub : DemandsIn Q (items (index p)) :=
      ⟨asked.labels, asked.words, asked.uses, asked.transitions, asked.normalizations, asked.named⟩
    have itemsSub : DemandsIn cleanItems (items (index p)) := growthItems_canonical_demands sub
    have lowOrder : M.growthOrder Q₀ ≤ Ns := (growthOrder Q sub).trans (le_max_right _ _)
    have under x : DemandsIn (M.need J equation ctx symbolSet free band Q₀ (M.growthOrder Q₀ + extraGrowth) x)
        ((A₀.working a).member x) := by
      have order : M.growthOrder Q₀ + extraGrowth ≤ Ns + Dw :=
        Nat.add_le_add lowOrder (le_max_right _ _)
      exact ((M.memberKept J equation ctx symbolSet free band).request_demandsIn itemsSub x order
        (concentricRoom (Fin.append b u) one_pos) (concentricRoom (Fin.append b u) one_pos)).trans (inW x)
    have reserve : levelGrowth ≤ m + 6 + Lv :=
      (le_max_right Lv₀ levelGrowth).trans (Nat.le_add_left _ _)
    let Hread : RateThreshold m := ⟨Hg.comparisons ++ Hm.comparisons⟩
    have split (i : ι) (x : ℝ) (ready : Hread.Ready (A.test i).path x) :
        Hg.Ready (A.test i).path x ∧ Hm.Ready (A.test i).path x :=
      (RateThreshold.ready_append Hg Hm).mp ready
    rw [growthPrice]
    exact M.member_growthWithRoot useCentral J equation ctx growthTails onU Q refines (Y.limitJets (Nat.succ_le_succ lowOrder))
      replyOnTrials gShape atlasE Dc ctxCore under
      (fun part mem => controlsGrowth part.1 part.2 (partsOf_subset (M.oldItems J) itemsSub mem) _ lowOrder)
      (reserve.trans contains.jet) (reserve.trans contains.taylor) ((Nat.cast_le.mpr reserve).trans contains.side)
      rules erased rooms ((Nat.le_add_right _ _ : m + 3 ≤ m + 3 + 3).trans low₁)
      η0 regular firstMarks (commonG.append commonm)
      (fun i z hit => markedEvaluation_cover
        (sharpSeed X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p))
          (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists (seed p i))
        (last i) Hm (commonm.eventually_ready i) (marked i) ⟨hit.1, (split i z.re hit.2).2⟩)
      (fun i sign j z here ready => (germsG i sign j z here (split i z.re ready).1).1)
      (fun s i sign j first z here ready => rootReads s i sign j first z here (split i z.re ready).1)
  let work := c.withItems (items (index p))
  let tests := A.withItems (items (index p))
  have growthE (Q : PacketRequest m n k b) (refines : Q.Refines work) : PacketLabelGrowth tests E Q (g' (index p) Q) := by
    obtain ⟨H, common, paid⟩ := growthAt Q refines
    exact ⟨H, common.expressions, paid⟩
  obtain ⟨H₀, common₀, ordinaryGrowth⟩ := growthAt work (PacketRequest.refines_refl _)
  have nonneg : 0 ≤ g' (index p) work := by
    rw [growthPrice]
    exact (growthConstant_pos _ (zero_lt_one.trans_le (le_max_left _ _))).le
  have columnDemands : MemberColumnDemands (S := S) old (A₀.working a) g (index p) ctx equation
      (X.clean (index p)) ((M.oldItems J).all (items (index p))) Ns := by
    refine ⟨wordsx, ?_, ?_, ?_, r, R', Q, hR, ?_, labs⟩
    · exact (main_labels_asked (contextSymbols S) (operand (index p)) (X.clean (index p)) (index p)
        equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw)
        (concentricRoom (Fin.append b u) one_pos)).trans (inW (index p)).labels
    · intro l sign j α asked
      exact (inW (index p)).uses _ (back_uses_asked (contextSymbols S) (operand (index p))
        (X.clean (index p)) (index p) equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band
        (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos) l sign j α asked)
    · intro s r
      exact (equation_labels_asked (contextSymbols S) (operand (index p)) (X.clean (index p)) (index p)
        equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw)
        (concentricRoom (Fin.append b u) one_pos) s r).trans (inW (equation r)).labels
    · intro j i im p
      exact ⟨growthExtension_withCeilingOf (ext₀ _ _ _ _ _ _) W, guard₀ _ _ _ _ _ _,
        ref j i im p, sideN j i im p, words₀ _ _ _ _ _ _⟩
  let Hsheet : RateThreshold m := ⟨Y.far.comparisons ++ Hg.comparisons⟩
  have sheets (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (below : z ∈ usablePacketBand (A.test i) sign j) (high : 0 < signedHeight sign z)
      (ready : Hsheet.Ready (A.test i).path z.re) : Nonempty (MarkedColumnSheet Y i sign j z) := by
    obtain ⟨native, germ⟩ := (RateThreshold.ready_append Y.far Hg).mp ready
    have logs := solved_logarithm X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p))
      (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists M.logs
    exact Y.exists_marked_column_sheet erased (flagOfItems (seed p i)) logs
      (fun l => (germsG i sign j z below.1 germ).1.logarithm l) below high native
  obtain ⟨Hc₀, price, commonC₀, positive, quiet⟩ :=
    columns (items (index p)) Ns a onU columnDemands δ δ0 lists A rooms carries Y (seed p) prepared
      commonm (Y.common.append commonG) Kread pread Kread0 prior sheets
  obtain ⟨level, large⟩ := exists_ownSize_large A rooms 1
  let Hlarge := farThreshold m level
  let tailGate : RateThreshold m := ⟨Hm.comparisons ++ Hlarge.comparisons⟩
  let germGate : RateThreshold m := ⟨Hg.comparisons ++ tailGate.comparisons⟩
  let gate : RateThreshold m := ⟨Hc₀.comparisons ++ germGate.comparisons⟩
  have commonGate : CommonFar tests gate := commonC₀.append (commonG.append (commonm.append (farThreshold_common A level)))
  let times (i : ι) := {u : ℝ | u ∈ OldSafe a c A i ∨ (A.test i).geometry.commonStart < u ∧ ForwardTarget A Hc₀ i u ∧
    GoodWindows (A.test i) c.collarWindowConstant (Icc (u - window c) (u + window c))
      (packetRealSourcePath (A.test i)) (solvedGood A₀ branch a δ (seed p i).lift) u}
  have split (i : ι) (x : ℝ) (h : gate.Ready (tests.test i).path x) :
      Hc₀.Ready (A.test i).path x ∧ Hg.Ready (A.test i).path x ∧ Hm.Ready (tests.test i).path x ∧ Hlarge.Ready (A.test i).path x := by
    obtain ⟨hc, rest⟩ := (RateThreshold.ready_append Hc₀ germGate).mp h
    obtain ⟨hg, rest⟩ := (RateThreshold.ready_append Hg tailGate).mp rest
    obtain ⟨hm, large⟩ := (RateThreshold.ready_append Hm Hlarge).mp rest
    exact ⟨hc, hg, hm, large⟩
  let Hc : RateThreshold m := ⟨gate.comparisons ++ H₀.comparisons⟩
  obtain ⟨commonC, safe⟩ := safeColumns_of_expensive_reads nonneg ordinaryGrowth commonGate common₀
    (fun i z hit => markedEvaluation_cover
      (sharpSeed X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p))
        (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists (seed p i))
      (last i) Hm (commonm.eventually_ready i) (marked i) ⟨hit.1, (split i z.re hit.2).2.2.1⟩)
    times (fun i u hu sign j z below ready pt off expensive => by
      obtain ⟨columnReady, germ, _, levelReady⟩ := split i z.re ready.2
      have paid := quiet i u hu sign j z below ⟨ready.1, columnReady⟩ pt off expensive
      exact column_growth_at_band_of_marked_reads (grow.mono (M.labels_subset lists) hg)
        (fun l => (growB l).mono (M.back_labels_subset lists l) (hb l)) lb words positive below
        (large i sign j z below.1 (farThreshold_ready levelReady)).1
        (V'.mark (A.test i).path.freeLog) (germsG i sign j z below.1 germ).1 (paid none) (fun l => paid (some l)))
  let Kc := max (2 * g' (index p) work) (growthConstant Ns (2 * price))
  have cutReady (i : ι) (u : ℝ) (h : Hc.Ready (A.test i).path u) : Hc₀.Ready (A.test i).path u := by
    exact (split i u ((RateThreshold.ready_append gate H₀).mp h).1).1
  let H : RateThreshold m := ⟨H'.comparisons ++ Hc.comparisons⟩
  have portions {i : ι} {t : ℝ} (h : H.Ready (A.test i).path t) :
      H'.Ready (A.test i).path t ∧ Hc.Ready (A.test i).path t := (RateThreshold.ready_append H' Hc).mp h
  let p' := min bandPrecision joinPrecision
  have p0 : 0 < p' := lt_min bandPositive joinPositive
  have boundsH : MemberBounds E H c' p' :=
    bounds.monoWithPrecisions (fun _ _ h => (portions h).1) (zero_le_one.trans c1) le_rfl
      (min_le_left _ _) (min_le_right _ _)
  have transH : PointTransitions (A.withItems (items (index p))) E H 1 ((closed p).cuts c) :=
    (trans 1 le_rfl).mono (fun _ _ h => (portions h).1) le_rfl
  obtain ⟨Mr, rulesM⟩ := exists_solvedEvaluation_rules X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p))
    (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists (c.withItems (items (index p)))
  exact ⟨solvedEvaluation X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
      (X.marks (index p)) X.tag X.direction lists (seed p) last commonm marked, H, c', p', Mr, Kc, (),
    fun i => rfl,
    fun i cc word z _ hz => solvedEvaluation_cutoff X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p))
      (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists (seed p) last commonm marked i cc word hz,
    commonH'.append commonC, zero_le_one.trans c1, p0, boundsH, transH,
    fun i => solvedEvaluation_live X.room X.path (operand (index p)) (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
      (X.marks (index p)) X.tag X.direction lists (seed p) last commonm marked i (),
    fun i cc z hz w hw => rulesM (seed p) last commonm marked i cc z hz w hw, growthE,
    fun i u start hit good => SafeColumn.mono (safe i u (Or.inr ⟨start, ⟨hit.1, hit.2.1, cutReady i u (portions hit.2.2).2⟩, good⟩))
      (fun _ h => (portions h).2) le_rfl,
    fun i u oldSafe => SafeColumn.mono (safe i u (Or.inl oldSafe)) (fun _ h => (portions h).2) le_rfl⟩

/-- One solved member pays its items, given what the sheets, the old list and the solved frame provide.
Source: `03-separation.tex:78–205,1107–1115`; `04-calculus.tex:46–158,280–313,407–429,494–537,889–1105`. -/
theorem memberPaysOnWindowWithRoot (ρ : ℝ) (window : PacketRequest m n k b → ℝ)
    (fittedRooms : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → Set (ComplexSpace n))
    (orders : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → ℕ)
    (settled : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → PacketRequest m n k b → Prop)
    (Admitted : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop) (marked : Prop)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (growthPrice : ∀ Q, g' e Q = M.growthPrice J equation ctx (M.paidSymbolSet J)
      (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) g (M.growthTails J).growthRequest Q)
    -- the sheets of the graph
    (rules : GraphRules G) (erased : ∀ φ sign j, G.erase (V'.mark φ sign j) = V.mark φ sign j)
    (Preparation : (Wi : PacketRequest m n k b) → (a : A₀.Answer) → (d : ℕ) →
      {c : PacketRequest m n k b} → {ι : Type} → {A : ControlledPacketTests F b c ι} →
      WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1) → Prop)
    (serves : ∀ (Wi : PacketRequest m n k b) (d B : ℕ) (a : A₀.Answer), A₀.On a univ →
      (A₀.working a).controls.jetOrder ≤ B → (A₀.working a).controls.taylorOrder ≤ B →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b, TrialControls G (fittedRooms Wi d B a) (A₀.working a).controls side (orders Wi d B a) c → settled Wi d B a c →
        ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → Admitted Wi d B a A →
        ∃ Y : WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1), Preparation Wi a d Y)
    (oldReply : ∀ (Wi : PacketRequest m n k b) (a : A₀.Answer) (d : ℕ) {c : PacketRequest m n k b} {ι : Type}
      {A : ControlledPacketTests F b c ι},
      ∀ Y : WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1),
        Preparation Wi a d Y → A₀.RepliesOnTrials a Y.serving.actual)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    (mainRoot : useCentral = false → ∀ (Wi : PacketRequest m n k b) (d B : ℕ) (a : A₀.Answer) {c : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b c ι),
      A.InAngularRooms → V'.carrier.Carries A → Admitted Wi d B a A →
      ∀ i sign (j : Fin m), j.val = 0 → ∀ z ∈ ((A.test i).geometry.room sign j).domain,
        RootReadAt (old e).core.toPacketAtlas (A.test i) (V'.mark (A.test i).path.freeLog) sign j z)
    -- the equation members and the context member
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    -- the regularity of the equations
    {η η' : ℝ} (η0 : 0 < η) (η'0 : 0 ≤ η') (regular : RegularBelow S J M.c₀ η)
    (regular' : RegularBelow S (limitJacobian P) M.c₀ η')
    -- the cleaned steps and the coefficient rooms of the last band on the trials
    (trimmed : ∀ (Wi : PacketRequest m n k b) (d : ℕ) (a : A₀.Answer), A₀.On a univ → ∀ {c : PacketRequest m n k b} {ι : Type}
      {A : ControlledPacketTests F b c ι} (Y : WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1)), Preparation Wi a d Y →
      ∃ (H₀ : RateThreshold m) (K₀ : ℝ), CommonFar Y.serving.actual H₀ ∧
        ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
          TrimmedAt (memberClean (X.clean e) s) j src (prefixOf j.castSucc ν) →
          (∃ a ∈ (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) src).tree.children sign j
            (prefixOf j.castSucc ν), a < 0) →
          OldStepAsked (M.need J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J)
            (M.paidSymbolSet_band J) Wi d) e equation (memberSymbolAsk (M.β J) (M.oldItems J) Wi) s src
            ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
          ∃ next' : Y.Index → Bool → Fin m → Tag, (∀ i (h : j.val + 1 < m), next' i sign j = Y.old i sign ⟨j.val + 1, h⟩) ∧
            StepsPaidAt Y.serving.actual Y.trials.point Y.trialOwner Y.old next' (fun sign j => S.context.logarithm sign j j)
              (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) src) true [⟨sign, j, prefixOf j.castSucc ν, β⟩] d H₀ K₀)
    -- the limiting Jacobian and the image of the ordinary neighbourhood
    (ρ0 : 0 < ρ) (graphNear : ∀ Wi d B a, ∀ t ∈ fittedRooms Wi d B a, t ∈ G.ordinary.complexDomain →
      G.ordinary.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ Metric.closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    -- the same germs at the seeds and at the marks
    (germs : ∀ (Wi : PacketRequest m n k b) (lists : ItemDomainLists m n b) {c : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
      ∀ seed : ∀ i, PacketFlagEvaluation (SC lists) ((A.withItems Wi).test i),
      (marked → ∀ i, (seed i).lift = V'.mark (A.test i).path.freeLog) → ∃ Hg : RateThreshold m, CommonFar A Hg ∧
        ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → Hg.Ready (A.test i).path z.re →
          SameGerms (SC lists) sign j ((seed i).lift sign j) (V'.mark (A.test i).path.freeLog sign j) ((A.test i).input z) ∧
            SameGerms (SC lists) sign j (V'.mark (A.test i).path.freeLog sign j) ((seed i).lift sign j) ((A.test i).input z))
    -- only the separate old column reads that exceed the owning scale
    (columns : ∀ (Wi : PacketRequest m n k b) (d : ℕ) (a : A₀.Answer), A₀.On a univ →
      MemberColumnDemands (S := S) old (A₀.working a) g e ctx equation (X.clean e) ((M.oldItems J).all Wi) d →
      ∀ δ : ℝ, 0 < δ → ∀ (lists : ItemDomainLists m n b) {c : PacketRequest m n k b}
      {ι : Type} (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
      ∀ (Y : WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1))
        (seed : ∀ i, PacketFlagEvaluation (SC lists) ((A.withItems Wi).test i)), Preparation Wi a d Y →
        ∀ {Hp Hs : RateThreshold m}, CommonFar A Hp → CommonFar A Hs →
      ∀ K p : ℝ, 0 ≤ K →
      (∀ s, BandsRead (memberAtlas (operand e) s) (memberClean (X.clean e) s) A
        (fun i => V'.mark (A.test i).path.freeLog) ((M.oldItems J).all Wi) d Hp M.c₀ K (bandSize A K) (bandMass A K p)) →
      (∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → Hs.Ready (A.test i).path z.re →
        Nonempty (MarkedColumnSheet Y i sign j z)) →
      ∃ (Hc : RateThreshold m) (Kc : ℝ), CommonFar A Hc ∧ 0 < Kc ∧
        ∀ i (u : ℝ), (u ∈ OldSafe a c A i ∨ (A.test i).geometry.commonStart < u ∧ ForwardTarget A Hc i u ∧
          GoodWindows (A.test i) c.collarWindowConstant (Icc (u - window c) (u + window c))
            (packetRealSourcePath (A.test i)) (solvedGood A₀ branch a δ (seed i).lift) u) →
          ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow Hc z.re →
            Hilbert16.OwningSymbols.ColumnPoint (A.test i) u sign j z → z ∉ ((A.test i).geometry.room sign j).fringe →
            (((A.test i).geometry.determination sign j).scale j z).re < (A.test i).path.enteringExceptional j →
            ∀ s, QuietReadAt (memberAtlas (operand e) s) (memberClean (X.clean e) s) (A.test i)
              (V'.mark (A.test i).path.freeLog) ((M.oldItems J).all Wi) d M.c₀ Kc sign j z) :
    MemberPaysOnWithControlsFor (G := G) A₀ V' branch g' OldSafe (X.withOperandRoot useCentral).atom e (M.memberKept J equation ctx (M.paidSymbolSet J)
      (M.paidSymbolSet_free J) (M.paidSymbolSet_band J)) window fittedRooms orders settled Admitted marked := by
  intro items
  obtain ⟨need, level, powers, depth, holds, pay⟩ :=
    memberPayPlanWithRoot useCentral M J equation ctx ρ window marked gShape growthPrice rules erased firstMarks atlasE Dc ctxCore
      η0 η'0 regular regular' ρ0 limitMargin items
  exact ⟨need, level, powers, depth, holds,
    pay fittedRooms orders settled Admitted Preparation serves oldReply mainRoot trimmed graphNear germs columns⟩

end MemberSetting

namespace MemberSetting

variable (M : MemberSetting X e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (equation : Fin q → Fin v) (ctx : Fin v)
  (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m) (free : ∀ T, (symbolSet T []).transitions = [])
  (band : ∀ T (t : TransitionRequest m), ∀ t' ∈ (symbolSet T [(t.sign, t.band)]).transitions, t'.band = t.band)

set_option quotPrecheck false in
local notation "SC" lists:max => listedCore (seriesCore G X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e))
  X.tag X.direction lists

/-- One solved member pays its items, given what the sheets, the old list and the solved frame provide.
Source: `03-separation.tex:78–205,1107–1115`; `04-calculus.tex:46–158,280–313,407–429,494–537,889–1105`. -/
theorem memberPaysOnWindow (ρ : ℝ)
    (fittedRooms : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → Set (ComplexSpace n))
    (orders : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → ℕ)
    (settled : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → PacketRequest m n k b → Prop)
    (Admitted : A₀.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop) (marked : Prop)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (growthPrice : ∀ Q, g' e Q = M.growthPrice J equation ctx (M.paidSymbolSet J)
      (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) g (M.growthTails J).growthRequest Q)
    -- the sheets of the graph
    (rules : GraphRules G) (erased : ∀ φ sign j, G.erase (V'.mark φ sign j) = V.mark φ sign j)
    (Preparation : (Wi : PacketRequest m n k b) → (a : A₀.Answer) → (d : ℕ) →
      {c : PacketRequest m n k b} → {ι : Type} → {A : ControlledPacketTests F b c ι} →
      WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1) → Prop)
    (serves : ∀ (Wi : PacketRequest m n k b) (d B : ℕ) (a : A₀.Answer), A₀.On a univ →
      (A₀.working a).controls.jetOrder ≤ B → (A₀.working a).controls.taylorOrder ≤ B →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b, TrialControls G (fittedRooms Wi d B a) (A₀.working a).controls side (orders Wi d B a) c → settled Wi d B a c →
        ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → Admitted a A →
        ∃ Y : WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1), Preparation Wi a d Y)
    (oldReply : ∀ (Wi : PacketRequest m n k b) (a : A₀.Answer) (d : ℕ) {c : PacketRequest m n k b} {ι : Type}
      {A : ControlledPacketTests F b c ι},
      ∀ Y : WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1),
        Preparation Wi a d Y → A₀.RepliesOnTrials a Y.serving.actual)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    (mainRoot : ∀ (a : A₀.Answer) {c : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b c ι),
      A.InAngularRooms → V'.carrier.Carries A → Admitted a A →
      ∀ i sign (j : Fin m), j.val = 0 → ∀ z ∈ ((A.test i).geometry.room sign j).domain,
        RootReadAt (old e).core.toPacketAtlas (A.test i) (V'.mark (A.test i).path.freeLog) sign j z)
    -- the equation members and the context member
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    -- the regularity of the equations
    {η η' : ℝ} (η0 : 0 < η) (η'0 : 0 ≤ η') (regular : RegularBelow S J M.c₀ η)
    (regular' : RegularBelow S (limitJacobian P) M.c₀ η')
    -- the cleaned steps and the coefficient rooms of the last band on the trials
    (trimmed : ∀ (Wi : PacketRequest m n k b) (d : ℕ) (a : A₀.Answer), A₀.On a univ → ∀ {c : PacketRequest m n k b} {ι : Type}
      {A : ControlledPacketTests F b c ι} (Y : WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1)), Preparation Wi a d Y →
      ∃ (H₀ : RateThreshold m) (K₀ : ℝ), CommonFar Y.serving.actual H₀ ∧
        ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
          TrimmedAt (memberClean (X.clean e) s) j src (prefixOf j.castSucc ν) →
          (∃ a ∈ (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) src).tree.children sign j
            (prefixOf j.castSucc ν), a < 0) →
          OldStepAsked (M.need J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J)
            (M.paidSymbolSet_band J) Wi d) e equation (memberSymbolAsk (M.β J) (M.oldItems J) Wi) s src
            ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
          ∃ next' : Y.Index → Bool → Fin m → Tag, (∀ i (h : j.val + 1 < m), next' i sign j = Y.old i sign ⟨j.val + 1, h⟩) ∧
            StepsPaidAt Y.serving.actual Y.trials.point Y.trialOwner Y.old next' (fun sign j => S.context.logarithm sign j j)
              (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) src) true [⟨sign, j, prefixOf j.castSucc ν, β⟩] d H₀ K₀)
    -- the limiting Jacobian and the image of the ordinary neighbourhood
    (ρ0 : 0 < ρ) (graphNear : ∀ Wi d B a, ∀ t ∈ fittedRooms Wi d B a, t ∈ G.ordinary.complexDomain →
      G.ordinary.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ Metric.closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    -- the same germs at the seeds and at the marks
    (germs : ∀ (Wi : PacketRequest m n k b) (lists : ItemDomainLists m n b) {c : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
      ∀ seed : ∀ i, PacketFlagEvaluation (SC lists) ((A.withItems Wi).test i),
      (marked → ∀ i, (seed i).lift = V'.mark (A.test i).path.freeLog) → ∃ Hg : RateThreshold m, CommonFar A Hg ∧
        ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → Hg.Ready (A.test i).path z.re →
          SameGerms (SC lists) sign j ((seed i).lift sign j) (V'.mark (A.test i).path.freeLog sign j) ((A.test i).input z) ∧
            SameGerms (SC lists) sign j (V'.mark (A.test i).path.freeLog sign j) ((seed i).lift sign j) ((A.test i).input z))
    -- only the separate old column reads that exceed the owning scale
    (columns : ∀ (Wi : PacketRequest m n k b) (d : ℕ) (a : A₀.Answer), A₀.On a univ →
      MemberColumnDemands (S := S) old (A₀.working a) g e ctx equation (X.clean e) ((M.oldItems J).all Wi) d →
      ∀ δ : ℝ, 0 < δ → ∀ (lists : ItemDomainLists m n b) {c : PacketRequest m n k b}
      {ι : Type} (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
      ∀ (Y : WindowSheetService G V V'.mark branch J ρ (A₀.working a).controls A (d + 1))
        (seed : ∀ i, PacketFlagEvaluation (SC lists) ((A.withItems Wi).test i)), Preparation Wi a d Y →
        ∀ {Hp Hs : RateThreshold m}, CommonFar A Hp → CommonFar A Hs →
      ∀ K p : ℝ, 0 ≤ K →
      (∀ s, BandsRead (memberAtlas (old e).core s) (memberClean (X.clean e) s) A
        (fun i => V'.mark (A.test i).path.freeLog) ((M.oldItems J).all Wi) d Hp M.c₀ K (bandSize A K) (bandMass A K p)) →
      (∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → Hs.Ready (A.test i).path z.re →
        Nonempty (MarkedColumnSheet Y i sign j z)) →
      ∃ (Hc : RateThreshold m) (Kc : ℝ), CommonFar A Hc ∧ 0 < Kc ∧
        ∀ i (u : ℝ), (u ∈ OldSafe a c A i ∨ (A.test i).geometry.commonStart < u ∧ ForwardTarget A Hc i u ∧
          GoodWindows (A.test i) c.collarWindowConstant (Icc (u - c.safeIntervalLength) (u + c.safeIntervalLength))
            (packetRealSourcePath (A.test i)) (solvedGood A₀ branch a δ (seed i).lift) u) →
          ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow Hc z.re →
            Hilbert16.OwningSymbols.ColumnPoint (A.test i) u sign j z → z ∉ ((A.test i).geometry.room sign j).fringe →
            (((A.test i).geometry.determination sign j).scale j z).re < (A.test i).path.enteringExceptional j →
            ∀ s, QuietReadAt (memberAtlas (old e).core s) (memberClean (X.clean e) s) (A.test i)
              (V'.mark (A.test i).path.freeLog) ((M.oldItems J).all Wi) d M.c₀ Kc sign j z) :
    MemberPaysOnWithControls A₀ X V' branch g' OldSafe e (M.memberKept J equation ctx (M.paidSymbolSet J)
      (M.paidSymbolSet_free J) (M.paidSymbolSet_band J)) fittedRooms orders settled Admitted marked :=
  memberPaysOnWindowWithRoot false M J equation ctx ρ (fun c => c.safeIntervalLength) fittedRooms orders settled (fun _ _ _ a {_ _} A => Admitted a A) marked gShape growthPrice
    rules erased Preparation serves oldReply firstMarks (fun _ _ _ _ => mainRoot) atlasE Dc ctxCore η0 η'0 regular regular'
    trimmed ρ0 graphNear limitMargin germs columns

end MemberSetting

#print axioms MemberSetting.memberPaysOnWindow
#print axioms MemberSetting.memberPayPlanAtOldControls
#print axioms MemberSetting.memberPayPlanWithRoot
#print axioms MemberSetting.memberPaysOnWindowWithRoot

end Hilbert16.CleanRoom.Series
