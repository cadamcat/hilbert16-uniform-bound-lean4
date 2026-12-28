import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.CutoffLosses
import Hilbert16.CleanRoom.Calculus.DefectSources
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.FringeReads
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.MarkEvaluation
import Hilbert16.CleanRoom.Calculus.MemberEstimates
import Hilbert16.CleanRoom.Calculus.MemberPoints
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeServed
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.ServedBandReads
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SheetMemberEstimates
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBandBounds
import Hilbert16.CleanRoom.Calculus.SolvedBandPaid
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedLabelSets
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedMemberAtlas
import Hilbert16.CleanRoom.Calculus.SolvedMemberBands
import Hilbert16.CleanRoom.Calculus.SolvedMemberBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberItems
import Hilbert16.CleanRoom.Calculus.SolvedMemberNodes
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedMemberSteps
import Hilbert16.CleanRoom.Calculus.SolvedMemberTails
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.SolvedReplies
import Hilbert16.CleanRoom.Calculus.SolvedTerminalCover
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.SourceSteps
import Hilbert16.CleanRoom.Calculus.SymbolCeilingRequests
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TerminalJets
import Hilbert16.CleanRoom.Calculus.TerminalReads
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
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

/-- The requested terminal coefficients of a core are bounded on every family of a request whose ordinary room fits it.
Source: `03-separation.tex:91–98`; `04-calculus.tex:95–109,407–415`. -/
theorem terminalBounded_of_fits {T : Type} {K : PacketCore T F n b} {c Wi : PacketRequest m n k b}
    (fits : OrdinaryRoomFits K (PacketRequest.empty c.ordinary) { c.withItems Wi with ordinaryDomainRequirements := [] }) :
    ∃ M : ℝ, ∀ {ι : Type} {A : ControlledPacketTests F b (c.withItems Wi) ι} (E : ∀ i, PacketEvaluation K (A.test i)),
      TerminalBounded E M := by
  classical
  refine ScaleLoss.exists_terminal_bound K (c.withItems Wi)
    (Wi.labels ∪ (Wi.domainUses.map fun v => (v.sign, v.label)).toFinset) (fun sign α h => ?_) (fun sign ν hν => ?_)
  · rcases h with h | ⟨v, hv, -, hs, hl, -⟩
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, by rw [hs, hl]⟩))
  · refine fits.1 sign (PacketLabel.leaf m ν) rfl ?_
    rcases Finset.mem_union.mp hν with h | h
    · exact Or.inl ⟨h, Finset.notMem_empty _⟩
    · obtain ⟨v, hv, e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      obtain ⟨hs, hl⟩ := Prod.mk.inj e
      exact Or.inr (Or.inl ⟨v, hv, List.not_mem_nil, hs, hl⟩)

namespace MemberSetting

variable (M : MemberSetting X e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (equation : Fin q → Fin v) (ctx : Fin v)
  (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m) (free : ∀ T, (symbolSet T []).transitions = [])
  (band : ∀ T (t : TransitionRequest m), ∀ t' ∈ (symbolSet T [(t.sign, t.band)]).transitions, t'.band = t.band)

/-- The request of kept items of the member at one old member, with all derivatives up to a length. -/
def need (Wi : PacketRequest m n k b) (d : ℕ) (x : Fin v) : PacketRequest m (n + q) k (Fin.append b u) :=
  MemberKept.request (M.memberKept J equation ctx symbolSet free band) Wi d (concentricRoom (Fin.append b u) one_pos) x

variable {J} in
theorem keptJ_base {o : OldItem m q} (ho : o ∈ M.keptJ) : o ∈ (M.oldItems J).base := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ho))

variable {J} in
theorem kept_transition (tr : TransitionRequest m) {o : OldItem m q} (ho : o ∈ M.kept tr) : o ∈ (M.oldItems J).transition tr :=
  kept_subset_transition X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e) M.kept_ceil tr
    (Finset.mem_union_left _ ho)

variable {J} in
set_option quotPrecheck false in
local notation "SC" lists:max => listedCore (seriesCore G X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e))
  X.tag X.direction lists

/-- One solved member pays its items, given what the sheets, the old list and the solved frame provide.
Source: `03-separation.tex:78–205,1107–1115`; `04-calculus.tex:46–158,280–313,407–429,494–537,889–1105`. -/
theorem memberPays (ρ : ℝ)
    -- the sheets of the graph
    (rules : GraphRules G) (erased : ∀ φ sign j, G.erase (V'.mark φ sign j) = V.mark φ sign j)
    (serves : ∀ N B : ℕ, ∃ jets : ℕ, ∀ O : PacketRequest m (n + q) k (Fin.append b u), O.jetOrder ≤ B → O.taylorOrder ≤ B →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b, TrialControls G near O side jets c → ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
        Nonempty (SheetService G V V'.mark branch J ρ O A N))
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    -- the equation members and the context member
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    -- the regularity of the equations
    {η η' : ℝ} (η0 : 0 < η) (η'0 : 0 ≤ η') (regular : RegularBelow S J M.c₀ η)
    (regular' : RegularBelow S (limitJacobian P) M.c₀ η')
    -- the tail requests of the owning symbols fixed for each part of the old items, whose demands are kept at the context member
    (tails : ∀ (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) (d : ℕ) (j : Fin m) (i : Fin q) (im : Bool),
      ∃ (R₀ Q₀ : PacketRequest m (n + q) k (Fin.append b u)) (hR : TailRequest j R₀) (hQ : TailRequest j Q₀),
        Q₀.GrowthExtension R₀ ∧ TailUsesGuarded R₀ ∧ R₀.retainedJoins = ∅ ∧
        (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q₀.derivatives) ∧
        (∀ s, itemLabels (contextSymbols S) (memberAtlas (old e).core s) (memberClean (X.clean e) s) T (.symbol j i im) ⊆ Q₀.labels) ∧
        (∀ τ ∈ symbolTransitions (nodeBudgets (M.β J)) T j i im bands, τ ∈ R₀.transitions) ∧
        DemandKept (symbolSet T bands) ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand R₀ hR) ∧
        DemandKept (symbolSet T bands) ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand Q₀ hQ))
    -- the old list reads the context member only before the ceiling
    (gCeiling : ∀ Q Q' : PacketRequest m (n + q) k (Fin.append b u), Q.SameBeforeCeiling Q' → g ctx Q = g ctx Q')
    -- the cleaned steps and the coefficient rooms of the last band on the trials
    (trimmed : ∀ (Wi : PacketRequest m n k b) (d : ℕ) (a : A₀.Answer), A₀.On a univ → ∀ {c : PacketRequest m n k b} {ι : Type}
      {A : ControlledPacketTests F b c ι} {N : ℕ} (Y : SheetService G V V'.mark branch J ρ (A₀.working a).controls A (N + 1)),
      ∃ (H₀ : RateThreshold m) (K₀ : ℝ), CommonFar Y.serving.actual H₀ ∧
        ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
          TrimmedAt (memberClean (X.clean e) s) j src (prefixOf j.castSucc ν) →
          OldStepAsked (fun y => (A₀.working a).member y) e equation (memberSymbolAsk (M.β J) (M.oldItems J) Wi) s src
            ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
          ∃ next' : Y.Index → Bool → Fin m → Tag, (∀ i (h : j.val + 1 < m), next' i sign j = Y.old i sign ⟨j.val + 1, h⟩) ∧
            StepsPaid Y.serving.actual Y.old next' (fun sign j => S.context.logarithm sign j j)
              (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) src) true [⟨sign, j, prefixOf j.castSucc ν, β⟩] d H₀ K₀)
    -- one radius of the item set of the symbols of each part whose ball lies in the coefficient rooms of the symbol atlases at
    -- the leaves of the raw items of the part and at the children of its asked transitions at the last band
    (symbolRooms : ∀ (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)), ∃ ρs ∈ (symbolSet T bands).radii,
      ∀ (s : Option (Fin m)) (j : Fin m) (i : Fin q) (im : Bool) (sign : Bool),
        (∀ ν : FlagExponent m, OldItem.raw (.symbol j i im) ν ∈ T →
          ν ∈ readLabels (contextSymbols S) (memberAtlas (old e).core s) (memberClean (X.clean e) s) sign (.symbol j i im) m →
          Metric.ball (fun l => ((Fin.append b u l : ℝ) : ℂ)) ρs ⊆
            coefficientRoom (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) (.symbol j i im)) sign
              (prefixOf (Fin.last m) ν)) ∧
        ∀ (j₀ : Fin m) (ν : FlagExponent m) (β : ℝ),
          (⟨sign, j₀, prefixOf j₀.castSucc ν, β⟩ : TransitionRequest m) ∈ symbolTransitions (nodeBudgets (M.β J)) T j i im bands →
          j₀.val + 1 = m →
          ∀ a' ∈ (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) (.symbol j i im)).tree.children sign j₀
            (prefixOf j₀.castSucc ν),
          a' < max 0 β + 1 → ∀ h : (PacketLabel.child j₀ (prefixOf j₀.castSucc ν) a').1.val = m,
            Metric.ball (fun l => ((Fin.append b u l : ℝ) : ℂ)) ρs ⊆
              coefficientRoom (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) (.symbol j i im)) sign (castLeaf _ h))
    (rawRooms : ∀ (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)), ∃ ρs ∈ (symbolSet T bands).radii,
      ∀ (s : Option (Fin m)) (src : Source m q) (sign : Bool) (ν : FlagExponent m), OldItem.raw src ν ∈ T →
        Metric.ball (fun l => ((Fin.append b u l : ℝ) : ℂ)) ρs ⊆
          coefficientRoom (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) src) sign (prefixOf (Fin.last m) ν))
    -- the limiting Jacobian and the image of the ordinary neighbourhood
    (ρ0 : 0 < ρ) (graphNear : ∀ t ∈ near, t ∈ G.ordinary.complexDomain →
      G.ordinary.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ Metric.closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    -- the reads of the roots
    (roots : ∀ {c : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
      ∀ s i, RootRead (memberAtlas (old e).core s) (A.test i) (V'.mark (A.test i).path.freeLog))
    -- the same germs at the seeds and at the marks
    (germs : ∀ (Wi : PacketRequest m n k b) (lists : ItemDomainLists m n b) {c : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
      ∀ seed : ∀ i, PacketFlagEvaluation (SC lists) ((A.withItems Wi).test i), ∃ Hg : RateThreshold m, CommonFar A Hg ∧
        ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → Hg.Ready (A.test i).path z.re →
          SameGerms (SC lists) sign j ((seed i).lift sign j) (V'.mark (A.test i).path.freeLog sign j) ((A.test i).input z) ∧
            SameGerms (SC lists) sign j (V'.mark (A.test i).path.freeLog sign j) ((seed i).lift sign j) ((A.test i).input z))
    -- the growth of the labels, the safe columns at the times whose windows are good, and the old safe columns
    (columns : ∀ (Wi : PacketRequest m n k b) (a : A₀.Answer) (δ : ℝ) (lists : ItemDomainLists m n b) {c : PacketRequest m n k b}
      {ι : Type}
      (A : ControlledPacketTests F b c ι) (seed : ∀ i, PacketFlagEvaluation (SC lists) ((A.withItems Wi).test i))
      (last : ι → Bool → G.Lift) {H : RateThreshold m} (common : CommonFar (A.withItems Wi) H)
      (marked : ∀ i (z : ℂ), ((A.withItems Wi).test i).InWindow H z.re →
        MarkedAt (SC lists) ((A.withItems Wi).test i) (seed i).lift (last i) z) (H' : RateThreshold m), CommonFar A H' →
      ∃ K : ℝ,
        (∀ Q, Q.Refines (c.withItems Wi) → PacketLabelGrowth (A.withItems Wi)
          (solvedEvaluation X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e) X.tag X.direction lists seed
            last common marked) Q (g' e Q)) ∧
        (∀ i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A H' i u →
          GoodWindows (A.test i) c.collarWindowConstant (Icc (u - c.safeIntervalLength) (u + c.safeIntervalLength))
            (packetRealSourcePath (A.test i)) (solvedGood A₀ branch a δ (seed i).lift) u →
          SafeColumn (solvedEvaluation X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e)
            X.tag X.direction lists seed last common marked i) H' K u) ∧
        ∀ i u, u ∈ OldSafe a c A i → SafeColumn (solvedEvaluation X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e)
          (X.marks e) X.tag X.direction lists seed last common marked i) H' K u) :
    MemberPays A₀ X V' branch near g' OldSafe e (M.memberKept J equation ctx symbolSet free band) := by
  classical
  intro items
  -- the items of the member, their longest word, the demands and the nodes
  let N : ℕ := (items e).derivatives.sup List.length
  have words : ∀ w ∈ (items e).derivatives, w.length ≤ N := fun w hw => Finset.le_sup (f := List.length) hw
  obtain ⟨XJ, Xd, wJ, wX, est⟩ := M.estimatesAt N
  obtain ⟨NnJ, δJ, αJ, δJ0, bandJ⟩ := M.nodesAt J M.keptJ XJ wJ
  choose NnT δT αT δT0 bandT using fun tr => M.nodesAt J (M.kept tr) (Xd tr) (wX tr)
  -- the growth of the labels and of the backgrounds
  obtain ⟨Ng, grow⟩ := M.labelItems.choose_spec.2 (mainLabelsOf X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e)
    (X.marks e) X.tag X.direction ItemDomainLists.empty (items e)) N
  choose Nb growB using fun l => (M.backItems l).choose_spec.2 (backLabelsOf X.room X.path (old e).core (X.clean e) (X.positive e)
    (X.inside e) (X.marks e) X.tag X.direction ItemDomainLists.empty (items e)) N
  obtain ⟨Nf, flat⟩ := exists_flat_growth_ge X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e) X.tag
    X.direction ItemDomainLists.empty M.c0 N
  -- the order of the sheets
  let NT : ℕ := (items e).transitions.foldr (fun tr acc => max (NnT tr) acc) 0
  let Ns : ℕ := max (max NnJ NT) (max (max Ng (Finset.univ.sup Nb)) Nf)
  have hJ : NnJ ≤ Ns := le_max_of_le_left (le_max_left _ _)
  have hT (tr : TransitionRequest m) (htr : tr ∈ (items e).transitions) : NnT tr ≤ Ns :=
    (le_foldr_max NnT _ tr htr).trans (le_max_of_le_left (le_max_right _ _))
  have hg : Ng ≤ Ns := le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have hb (l : Fin m) : Nb l ≤ Ns :=
    (Finset.le_sup (Finset.mem_univ l)).trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
  have hf : Nf ≤ Ns := le_max_of_le_right (le_max_right _ _)
  -- the tail requests of the owning symbols fixed for the parts of the old items, their words and orders, and their side needs
  let parts := partsOf (M.oldItems J) (items e)
  let r : ℕ := parts.length
  let sym (j : Fin m) (i : Fin q) (im : Bool) := contextSymbols S j (unknownDerivativeSlot n k i im)
  choose R₀ Q₀ hR₀ hQ₀ ext₀ guard₀ joins₀ words₀ labels₀ asks₀ keptR keptQ using tails
  let DR (y : Fin r × Fin m × Fin q × Bool) := (sym y.2.1 y.2.2.1 y.2.2.2).demand
    (R₀ (parts.get y.1).1 (parts.get y.1).2 Ns y.2.1 y.2.2.1 y.2.2.2) (hR₀ _ _ _ _ _ _)
  let DQ (y : Fin r × Fin m × Fin q × Bool) := (sym y.2.1 y.2.2.1 y.2.2.2).demand
    (Q₀ (parts.get y.1).1 (parts.get y.1).2 Ns y.2.1 y.2.2.1 y.2.2.2) (hQ₀ _ _ _ _ _ _)
  obtain ⟨Dw, hDw⟩ : ∃ D : ℕ, ∀ y : Fin r × Fin m × Fin q × Bool,
      (DR y).derivatives.sup List.length + (DQ y).derivatives.sup List.length ≤ D :=
    ⟨_, fun y => Finset.le_sup (f := fun y => (DR y).derivatives.sup List.length + (DQ y).derivatives.sup List.length)
      (Finset.mem_univ y)⟩
  obtain ⟨Lv, hLv⟩ : ∃ L : ℕ, ∀ y : Fin r × Fin m × Fin q × Bool, ⌈(sym y.2.1 y.2.2.1 y.2.2.2).sideNeed
      (R₀ (parts.get y.1).1 (parts.get y.1).2 Ns y.2.1 y.2.2.1 y.2.2.2) (g ctx (DR y))⌉₊ + (DR y).jetOrder + (DR y).taylorOrder +
      (DQ y).jetOrder + (DQ y).taylorOrder ≤ L :=
    ⟨_, fun y => Finset.le_sup (f := fun y => ⌈(sym y.2.1 y.2.2.1 y.2.2.2).sideNeed
      (R₀ (parts.get y.1).1 (parts.get y.1).2 Ns y.2.1 y.2.2.1 y.2.2.2) (g ctx (DR y))⌉₊ + (DR y).jetOrder + (DR y).taylorOrder +
      (DQ y).jetOrder + (DQ y).taylorOrder) (Finset.mem_univ y)⟩
  refine ⟨M.need J equation ctx symbolSet free band (items e) (Ns + Dw), m + 6 + Lv, [],
    fun x => MemberKept.holds_request _ _ _ _ x, fun B => ?_⟩
  obtain ⟨jets₀, serveB⟩ := serves (Ns + 1) B
  refine ⟨max jets₀ (m + 6), fun a onU contains orderJ orderT => ?_⟩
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
  have symIn (p : Fin r) := symbols_in (contextSymbols S) (old e).core (X.clean e) e equation ctx symbolSet (nodeBudgets (M.β J))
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
      ∀ y ∈ itemLabels (contextSymbols S) (memberAtlas (old e).core s) (memberClean (X.clean e) s) ((M.oldItems J).all (items e))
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
  obtain ⟨side₀, trial⟩ := serveB (A₀.working a).controls orderJ orderT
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
  refine ⟨max side₀ sideS, fun c follows listsF w index p hp closed ordinaryC fitsC fitsBackC ι A rooms carries seed lifts δ _ => ?_⟩
  subst hp
  let lists : ItemDomainLists m n b := listsF (index p)
  -- the sheet service over the family
  have trialC : TrialControls G near (A₀.working a).controls side₀ jets₀ c :=
    { follows.toTrialControls with
      side_le := (le_max_left _ _).trans follows.side_le
      jets_le := (le_max_left _ _).trans follows.jets_le
      taylor_le := (le_max_left _ _).trans follows.taylor_le }
  obtain ⟨Y⟩ := trial c trialC ι A rooms carries
  have low₁ : m + 6 ≤ c.taylorOrder := (le_max_right _ _).trans follows.taylor_le
  have low' : m + 6 ≤ (A₀.working a).controls.taylorOrder := le_trans (Nat.le_add_right _ _) contains.taylor
  have wordsx (x : Fin v) : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ Ns →
      w ∈ ((A₀.working a).member x).derivatives :=
    fun w hw => (inW x).words (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr (hw.trans (Nat.le_add_right _ _)))
  -- what the old answer pays for the atlases
  obtain ⟨Hp, κ, K, pp, Mf, K₀, p₀, next, κle, paid⟩ := Y.exists_member_atlasPaid A₀ onU carries.tuned (x := index p) rfl
    M.backAtlas (t := (M.oldItems J).all (items (index p))) (d := Ns) le_rfl (fun r => M.equation_zero r) (PacketRequest.refines_refl _) boundx (wordsx _)
    ((main_labels_asked (contextSymbols S) (old (index p)).core (X.clean (index p)) (index p) equation ctx symbolSet
      (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos)).trans
      (inW (index p)).labels)
    (fun l sign j α h => (inW (index p)).uses _ (back_uses_asked (contextSymbols S) (old (index p)).core (X.clean (index p)) (index p)
      equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos)
      l sign j α h))
    atlasE (fun r => (A₀.working a).member (equation r)) (fun _ => PacketRequest.refines_refl _) (fun r => wordsx (equation r))
    (fun s r => (equation_labels_asked (contextSymbols S) (old (index p)).core (X.clean (index p)) (index p) equation ctx symbolSet
      (nodeBudgets (M.β J)) (M.oldItems J) free band (items (index p)) (Ns + Dw) (concentricRoom (Fin.append b u) one_pos) s r).trans
      (inW (equation r)).labels)
    boundE Dc ctxCore
    (fun s j i im => ⟨r, R' j i im, Q j i im, hR j i im, hQ j i im, fun p => ⟨growthExtension_withCeilingOf (ext₀ _ _ _ _ _ _) W,
      guard₀ _ _ _ _ _ _, ref j i im p, ref' j i im p, sideN j i im p, words₀ _ _ _ _ _ _, boundT j i im p⟩, labs s j i im⟩)
  -- the convex compact set of the terminal reads and the fitting rooms of the old members
  obtain ⟨Zc, convexZ, compactZ, germZ, subZ, radiusZ, boxZ, roomZ⟩ :=
    Y.exists_terminalReadRoom follows.toTrialControls ρ0 graphNear
  have marginZ := fun sign w hw => limitMargin sign w (radiusZ hw)
  have fitsOld (x : Fin v) := (A₀.fits a x (A₀.on_subset a univ {x} (subset_univ _) onU)).1
  -- the leaf set lies in the balls of the radii of the symbols which the context member asks
  have symbolBall (Pt : Finset (OldItem m q) × List (Bool × Fin m)) (hPt : Pt ∈ partsOf (M.oldItems J) (items (index p)))
      (ρs : ℝ) (hρ : ρs ∈ (symbolSet Pt.1 Pt.2).radii) : Zc ⊆ Metric.ball (fun l => ((Fin.append b u l : ℝ) : ℂ)) ρs := by
    have named := (inW ctx).named _ ((symbols_in (contextSymbols S) (old (index p)).core (X.clean (index p)) (index p) equation ctx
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
  -- what the old answer pays for the steps
  obtain ⟨Hs, Ks, commonS, steps⟩ := Y.exists_member_steps A₀ onU carries.tuned (x := index p) rfl M.backAtlas (wordsx _) atlasE
    (fun r => wordsx (equation r)) Dc ctxCore (symbolAsk := memberSymbolAsk (M.β J) (M.oldItems J) (items (index p)))
    (fun j i im => ⟨r, R' j i im, Q j i im, hR j i im, hQ j i im, fun p => ⟨growthExtension_withCeilingOf (ext₀ _ _ _ _ _ _) W,
      guard₀ _ _ _ _ _ _, ref j i im p, ref' j i im p, sideN j i im p, words₀ _ _ _ _ _ _⟩, asks j i im⟩)
    (trimmed (items (index p)) Ns a onU Y) stepRoomsY
  -- one threshold
  let Hq : RateThreshold m := ⟨Hp.comparisons ++ Hs.comparisons⟩
  have commonQ : CommonFar Y.serving.actual Hq := (paid none).common.append commonS
  have toP : ∀ i x, Hq.Ready (Y.serving.actual.test i).path x → Hp.Ready (Y.serving.actual.test i).path x :=
    fun i x h => ((RateThreshold.ready_append Hp Hs).mp h).1
  have toS : ∀ i x, Hq.Ready (Y.serving.actual.test i).path x → Hs.Ready (Y.serving.actual.test i).path x :=
    fun i x h => ((RateThreshold.ready_append Hp Hs).mp h).2
  have paid' (s : Option (Fin m)) := (paid s).mono commonQ toP
  -- the steps which the nodes read are asked
  obtain ⟨owners, eqs, itemsB, itemsT⟩ := member_asks (symbols := contextSymbols S) (C := (old (index p)).core)
    (clean := X.clean (index p)) (e := index p) (equation := equation) (ctx := ctx) (symbolSet := symbolSet) (β := M.β J)
    (O := M.oldItems J) (free := free) (band := band) (Wi := items (index p)) (d := Ns + Dw) (room := concentricRoom (Fin.append b u) one_pos)
    (W := fun y => (A₀.working a).member y) inW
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
  obtain ⟨bandsJ, bandsT⟩ := Y.member_bands (C := (old (index p)).core) (clean := X.clean (index p)) (β := M.β J)
    (extras := M.extras J) (gain := M.gain) (c₀ := M.c₀) (t := (M.oldItems J).all (items (index p))) (d := Ns) (H := Hq) (K := Ks)
    (keptJ := M.keptJ) (kept := M.kept) (XJ := XJ) (Xd := Xd) (Wi := items (index p)) (W := fun y => (A₀.working a).member y)
    (x := index p) (equation := equation) (symbolAsk := memberSymbolAsk (M.β J) (M.oldItems J) (items (index p)))
    (fun i => bandJ Y hJ i) (fun tr htr => fun i => bandT tr Y (hT tr htr) i)
    (fun s sign j nx hf Z β' asked => (steps s sign j nx hf Z β' asked).mono_threshold toS) M.joins_subset
    (fun tr htr => M.transition_subset htr) owners eqs (fun i o ho => itemsB i o (M.keptJ_base ho))
    (fun tr htr s o ho => itemsT tr htr s o (M.kept_transition tr ho)) weightJ weightT (paid' none).follows
  -- the estimates of the member
  obtain ⟨M', termB⟩ := terminalBounded_of_fits (fitsC p)
  obtain ⟨Hg, commonG, germsG⟩ := germs (items (index p)) lists A rooms carries (seed p)
  -- The context radius of each part covers every raw coefficient of that part.
  have overZ : ∀ s, LeavesOver (contextSymbols S) (memberAtlas (old (index p)).core s) (memberClean (X.clean (index p)) s)
      (rawLabels ((M.oldItems J).all (items (index p)))) Zc := by
    intro s x hx sign _
    obtain ⟨src, ν⟩ := x
    have raw : OldItem.raw src ν ∈ (M.oldItems J).all (items (index p)) := raw_mem_of_mem_rawLabels hx
    obtain ⟨Pt, hPt, hraw⟩ := exists_part_of_mem_all raw
    obtain ⟨ρs, hρ, ballIn⟩ := rawRooms Pt.1 Pt.2
    exact (symbolBall Pt hPt ρs hρ).trans (ballIn s src sign ν hraw)
  let last : ι → Bool → G.Lift := fun _ _ => X.tag
  have terminal (i : ι) := terminalCovered_of_leaf_rooms X.room X.path (old (index p)).core
    (X.clean (index p)) (X.positive (index p)) (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists
    ((A.withItems (items (index p))).test i) (last i)
    (mainLabelsOf X.room X.path (old (index p)).core (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
      (X.marks (index p)) X.tag X.direction lists (c.withItems (items (index p))))
    (backLabelsOf X.room X.path (old (index p)).core (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
      (X.marks (index p)) X.tag X.direction lists (c.withItems (items (index p))))
    Hg rules M.c0 η'0 regular' (overZ none) (fun l => overZ (some l))
    (fun sign x hx => (marginZ sign x hx).2) roomZ (fun y hy => M.cover lists hy) (fun l y hy => M.cover_background lists l hy)
    (fun sign ν hy => (fitsC p).1 sign (PacketLabel.leaf m ν) rfl
      (newLabel_of_mainLabelsOf X.room X.path (old (index p)).core (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
        (X.marks (index p)) X.tag X.direction lists hy c.ordinary)) (fitsBackC p)
  obtain ⟨tl, lb⟩ := labelsOf_sets X.room X.path (old (index p)).core (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
    (X.marks (index p)) X.tag X.direction lists (c.withItems (items (index p)))
  obtain ⟨Hm, commonm, marked, H', c', p', commonH', c1, p0, bounds, trans⟩ :=
    est lists Y (items (index p)) rules erased rooms low₁ low' firstMarks words tl lb paid' M.main_zero η0 η'0 regular regular'
      convexZ compactZ overZ marginZ boxZ roomZ bandsJ bandsT (fun y hy => M.cover lists hy) (fun l y hy => M.cover_background lists l hy)
      ((grow.mono (M.labels_subset lists) hg))
      (fun l => ((growB l).mono (M.back_labels_subset lists l) (hb l)))
      (flat Ns hf) termB (seed p) last commonG germsG commonG terminal (roots A rooms carries) ((closed p).cuts c)
      (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  -- the reply of the member
  obtain ⟨Kc, growthE, goodE, safeE⟩ := columns (items (index p)) a δ lists A (seed p) last commonm marked H' commonH'
  obtain ⟨Mr, rulesM⟩ := exists_solvedEvaluation_rules X.room X.path (old (index p)).core (X.clean (index p)) (X.positive (index p))
    (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists (c.withItems (items (index p)))
  exact ⟨solvedEvaluation X.room X.path (old (index p)).core (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
      (X.marks (index p)) X.tag X.direction lists (seed p) last commonm marked, H', c', p', Mr, Kc, (),
    fun i => rfl,
    fun i cc word z _ hz => solvedEvaluation_cutoff X.room X.path (old (index p)).core (X.clean (index p)) (X.positive (index p))
      (X.inside (index p)) (X.marks (index p)) X.tag X.direction lists (seed p) last commonm marked i cc word hz,
    commonH', zero_le_one.trans c1, p0, bounds, trans 1 le_rfl,
    fun i => solvedEvaluation_live X.room X.path (old (index p)).core (X.clean (index p)) (X.positive (index p)) (X.inside (index p))
      (X.marks (index p)) X.tag X.direction lists (seed p) last commonm marked i (),
    fun i cc z hz w hw => rulesM (seed p) last commonm marked i cc z hz w hw, growthE, goodE, safeE⟩

end MemberSetting

#print axioms terminalBounded_of_fits
#print axioms MemberSetting.memberPays

end Hilbert16.CleanRoom.Series
