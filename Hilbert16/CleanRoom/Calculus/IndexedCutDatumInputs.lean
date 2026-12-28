import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FiniteListCopies
import Hilbert16.CleanRoom.Calculus.IndexedCutGeometry
import Hilbert16.CleanRoom.Calculus.IndexedListedLaw
import Hilbert16.CleanRoom.Calculus.IndexedSolvedCutInputs
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RestrictedSlotAtMarks
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.RootSeriesReads
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SeriesLeafCopies
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCoherence
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedCoresCoherence
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedListOfMembers
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.Calculus.SolvedMemberLaws
import Hilbert16.CleanRoom.Calculus.SolvedMemberReads
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SymbolRawsAtMarks
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The swept answers and datum inputs of an indexed cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : ListAnswers V L G}

/-- The selected occurrences use the same short-window replies and sweep
bounds of their original answers. -/
theorem ListAnswers.ShortWindows.comap_IndexedCutDatumInputs (short : S.ShortWindows) {s : ℕ} (index : Fin s → Fin v) :
    (S.comap index).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ part on ι A angular carried seed marks δ positive := by
    have includes : S.On a (range fun e => index (part e)) := by
      rw [show (fun e => index (part e)) = index ∘ part from rfl, range_comp]
      exact on
    exact short.reply a (fun e => index (part e)) includes ι A angular carried seed marks δ positive

/-- Reading the same selected answers at the smaller chart power keeps their
short-window replies on the carried families. -/
theorem ListAnswers.ShortWindows.atPower (short : S.ShortWindows) {p : ℝ} (low : 2 < p) (high : p ≤ V.power) :
    (S.atPower low high).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ index on ι A angular carried seed marks δ positive :=
    short.reply a index on ι A angular (V.carries_of_atPower low high carried) seed marks δ positive

#print axioms ListAnswers.ShortWindows.comap_IndexedCutDatumInputs
#print axioms ListAnswers.ShortWindows.atPower

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {wide : WideChart S.context} {square : WideSquare S wide} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  {V : ServedChart S.context} {near : ℕ → Set (ComplexSpace (n + q))} {order : ℕ}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}

open Set Hilbert16.CleanRoom.JointGrowth

/-- The selected old readings give the central solved atoms' mark
reads on the same graph. Each old read uses the cut's selected power.
Source: `04-calculus.tex:90–109,197–241,905–953,998–1004`. -/
theorem frameCutCentralReads_of_occurrences (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core)
    (frame : ∀ e, FrameOf (raw 0).core (raw e).core)
    (contains : ∀ e, (raw 0).core.realDomain ⊆ (raw e).core.realDomain)
    (oldChart : ServedChart S.context)
    (readOld : ∀ e, ReadsAtMarks (oldChart.restrict cut).carrier oldChart.mark (raw e).core)
    (equations : CarriesEquations P raw) (context : CarriesContext S raw)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
    (served : ServedChart H.wideChartCore) (chart : served.chart = H.wideChartCore)
    (marks : served.mark = fun φ sign j => pathMark H.old S.context.firstBand φ sign j) :
    let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
    let slot := frameCutServedChartOfWide_of_occurrences H cut frame contains clean positive tag direction lists served
    ∀ e, ReadsAtMarks slot.carrier slot.mark (members.atom lists e).core := by
  let geometry := frameCutGeometry_of_occurrences H cut frame contains
  let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
  let slot := frameCutServedChartOfWide_of_occurrences H cut frame contains clean positive tag direction lists served
  have oldReads (e : Fin v) : ReadsAtMarks oldChart.carrier oldChart.mark (raw e).core :=
    readsAtMarks_unrestrict (V := oldChart) cut (readOld e)
  have contextRead : ReadsAtMarks oldChart.carrier oldChart.mark S.context :=
    contextRead_of_carries (V := oldChart) context oldReads
  have sheets : SheetsAtMarks H.graph oldChart slot := by
    refine H.sheetsAtMarks_of_background oldChart slot (fun sign j => ?_) marks ?_
    · change (H.graph.atDepth sign j.castSucc).pullback H.graph.erase ((raw 0).core.background sign j j) = _
      rw [cut.background]
    · change served.chart.realDomain ⊆ H.wideChartCore.realDomain
      rw [chart]
  change ∀ e : Fin v, ReadsAtMarks slot.carrier slot.mark (members.atom lists e).core
  intro e
  have read : ReadsAtMarks slot.carrier slot.mark (members.core e) :=
    rootSeries_readsAtMarks H sheets contextRead (equationsRead_of_carries (V := oldChart) equations oldReads)
      (functionsReadAtMarks_symbolRaws oldChart contextRead) (frameCutRoom H cut) H.markPath (raw e).core
      (clean e) (positive e) (fun y hy => (geometry e y hy).1) (fun y hy => (geometry e y hy).2) (oldReads e)
  intro Q ι A angular carried seed
  obtain ⟨far, common, same⟩ := read A angular carried seed
  refine ⟨far, common, fun i sign j z here ready => ?_⟩
  obtain ⟨rawRead, backgroundRaw, background, logarithm⟩ := same i sign j z here ready
  exact ⟨rawRead, backgroundRaw, background, logarithm⟩

#print axioms frameCutCentralReads_of_occurrences

/-- The selected indexed old readings give the central solved atoms' mark
reads on the same graph. Each old read uses the cut's selected power.
Source: `04-calculus.tex:90–109,197–241,905–953,998–1004`. -/
theorem indexedFrameCutCentralReads (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core) {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (listed : JointGrowth.Indexed.ListedOn ((V.restrict cut).atPower p low high) near order
      (fun e => (raw e).core))
    (equations : CarriesEquations P raw) (context : CarriesContext S raw)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
    (served : ServedChart H.wideChartCore) (chart : served.chart = H.wideChartCore)
    (marks : served.mark = fun φ sign j => pathMark H.old S.context.firstBand φ sign j) :
    let members := (indexedFrameCutMembers H cut low high listed clean positive tag direction).withOperandRoot true
    let slot := indexedFrameCutServedChartOfWide H cut low high listed clean positive tag direction lists served
    ∀ e, ReadsAtMarks slot.carrier slot.mark (members.atom lists e).core :=
  frameCutCentralReads_of_occurrences H cut listed.frameOf listed.realRoom_subset (V.atPower p low high) (listed.selectedLaw.reads.2)
    equations context clean positive tag direction lists served chart marks

#print axioms indexedFrameCutCentralReads

/-- The selected central atoms provide the mark reads, terminal labels and
coherence of the native member datum plans at their own requests.
Source: `03-separation.tex:91–112,142–172,187–205`;
`04-calculus.tex:90–109,197–241,905–953,998–1004`. -/
theorem frameCutNativeDatumGeometry_of_occurrences (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core)
    (frame : ∀ e, FrameOf (raw 0).core (raw e).core)
    (contains : ∀ e, (raw 0).core.realDomain ⊆ (raw e).core.realDomain)
    (oldChart : ServedChart S.context)
    (readOld : ∀ e, ReadsAtMarks (oldChart.restrict cut).carrier oldChart.mark (raw e).core)
    (equations : CarriesEquations P raw) (context : CarriesContext S raw)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
    (served : ServedChart H.wideChartCore) (chart : served.chart = H.wideChartCore)
    (marks : served.mark = fun φ sign j => pathMark H.old S.context.firstBand φ sign j) (coherence : ℕ) :
    let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
    let first := members.sameFrame lists Subset.rfl
    let atoms := fun e => first.atom (members.atom lists e)
    let slot := frameCutServedChartOfWide_of_occurrences H cut frame contains clean positive tag direction lists served
    (∀ e, ReadsAtMarks slot.carrier slot.mark (atoms e).core) ∧
      (∀ e, TerminalMarksFree (atoms e).core.toPacketAtlas) ∧
      (∀ e l, TerminalMarksFree ((atoms e).core.backgroundAtlas l)) ∧
      ∀ e (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (atoms e).core R),
        PacketCoherence (atoms e).core coherence plan := by
  let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
  let geometry := frameCutGeometry_of_occurrences H cut frame contains
  dsimp only
  refine ⟨frameCutCentralReads_of_occurrences H cut frame contains oldChart readOld equations context clean positive tag direction lists served chart marks,
    ?_, ?_, ?_⟩
  · intro e
    exact labelAtlas_marksFree _ H.terminal_copies fun sign ν => scalarLabels_leaf_copies
      (rootCore (raw e).core).toPacketAtlas sign H.graph (clean e) (positive e) ν
  · intro e l
    exact labelAtlas_marksFree _ H.terminal_copies fun sign ν => scalarLabels_leaf_copies
      ((raw e).core.backgroundAtlas l) sign H.graph true (fun _ => (raw e).core.background_positive l) ν
  · intro e plan
    let C := rootCore (raw e).core
    have germs : PathGerms (members.core e) H.markPath :=
      H.labelCore_pathGerms (frameCutRoom H cut) H.markPath (fun _ _ same => same) C
        (scalarLabels H.graph C.toPacketAtlas (clean e) (positive e)) (backgroundLabels H.graph C)
        (fun sign j l => seriesLabels_zero _ _ H.graph (C.background_positive l) sign j)
        (fun l => solvedArray_positive _ _ H.graph.ordinary (C.background_positive l))
        (fun l sign j a h => seriesChildren_nonneg _ _ H.graph.ordinary (C.background_positive l) sign j a h)
        (fun y hy => (geometry e y hy).1) (fun y hy => (geometry e y hy).2)
    exact (listedCore_pathGerms germs tag direction (lists e)).coherence
      (fun _ _ same => by
        have path := congrArg Prod.snd same
        exact path) coherence plan

#print axioms frameCutNativeDatumGeometry_of_occurrences

/-- The selected central atoms provide the mark reads, terminal labels and
coherence of the native member datum plans at their own requests.
Source: `03-separation.tex:91–112,142–172,187–205`;
`04-calculus.tex:90–109,197–241,905–953,998–1004`. -/
theorem indexedFrameCutNativeDatumGeometry (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core) {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (listed : JointGrowth.Indexed.ListedOn ((V.restrict cut).atPower p low high) near order
      (fun e => (raw e).core))
    (equations : CarriesEquations P raw) (context : CarriesContext S raw)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
    (served : ServedChart H.wideChartCore) (chart : served.chart = H.wideChartCore)
    (marks : served.mark = fun φ sign j => pathMark H.old S.context.firstBand φ sign j) (coherence : ℕ) :
    let members := (indexedFrameCutMembers H cut low high listed clean positive tag direction).withOperandRoot true
    let first := members.sameFrame lists Subset.rfl
    let atoms := fun e => first.atom (members.atom lists e)
    let slot := indexedFrameCutServedChartOfWide H cut low high listed clean positive tag direction lists served
    (∀ e, ReadsAtMarks slot.carrier slot.mark (atoms e).core) ∧
      (∀ e, TerminalMarksFree (atoms e).core.toPacketAtlas) ∧
      (∀ e l, TerminalMarksFree ((atoms e).core.backgroundAtlas l)) ∧
      ∀ e (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (atoms e).core R),
        PacketCoherence (atoms e).core coherence plan :=
  frameCutNativeDatumGeometry_of_occurrences H cut listed.frameOf listed.realRoom_subset (V.atPower p low high) (listed.selectedLaw.reads.2)
    equations context clean positive tag direction lists served chart marks coherence

#print axioms indexedFrameCutNativeDatumGeometry

/-- The selected old swept answers supply the old list seen by the fitted
solve. The occurrences and the short windows are retained at the cut's
own power. Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:42–77,223–241,905–953,1068–1087`. -/
theorem indexedFrameCutOldSweptAnswers (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core) {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (listed : JointGrowth.Indexed.ListedOn ((V.restrict cut).atPower p low high) near order
      (fun e => (raw e).core))
    {t : ℕ} {Y : Fin t → FrameAtom (raw 0).core} (index : Fin v ↪ Fin t)
    (same : ∀ e, (Y (index e)).core = (raw e).core)
    {growth : Fin t → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
    (shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R)
    (old : ListAnswers ((V.restrict cut).atPower p low high) Y growth) (short : old.ShortWindows) :
    let atoms := fun e => ((indexed_frameCutGeometry H cut low high listed).1 e).atom
    ∃ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ),
      (∀ e Q R, Q.SameGrowthShape R → g e Q = g e R) ∧
      ∃ selected : ListAnswers ((V.atPower p low high).restrict cut) atoms g, selected.ShortWindows := by
  dsimp only
  have atoms : (fun e => ((indexed_frameCutGeometry H cut low high listed).1 e).atom) =
      fun e => Y (index e) :=
    funext fun e => FrameAtom.eq_of_core (same e).symm
  rw [atoms]
  let selected := old.comap index
  exact ⟨fun e => growth (index e), fun e => shape (index e), selected, short.comap_IndexedCutDatumInputs index⟩

#print axioms indexedFrameCutOldSweptAnswers

/-- The selected old indexed members contain the original equation and
context atlases and use the backgrounds of the evaluated chart.
Source: `04-calculus.tex:197–241,663–673,905–1016,1068–1087`. -/
theorem indexedFrameCutNativeOldSymbols (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core) {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (listed : JointGrowth.Indexed.ListedOn ((V.restrict cut).atPower p low high) near order
      (fun e => (raw e).core))
    (equations : CarriesEquations P raw) (context : CarriesContext S raw) :
    let chart := V.atPower p low high
    let atoms := fun e => ((indexed_frameCutGeometry H cut low high listed).1 e).atom
    ∃ (eqIndex : Fin q → Fin v) (ctx : Fin v),
      (∀ r, (atoms (eqIndex r)).core.toPacketAtlas = (P.equation r).toPacketAtlas) ∧
      (atoms ctx).core.toPacketAtlas = S.context.toPacketAtlas ∧
      (∀ e, (atoms e).core.background = chart.chart.background) ∧
      ∀ e, (atoms e).core.logarithm = chart.chart.logarithm := by
  dsimp only
  choose eqIndex eqInside eqCore using equations
  obtain ⟨ctx, _, contextCore⟩ := context
  have contextAtlas := congrArg PacketCore.toPacketAtlas contextCore
  refine ⟨eqIndex, ctx, ?_, contextAtlas, ?_, ?_⟩
  · intro r
    have atlas := congrArg PacketCore.toPacketAtlas (eqCore r)
    exact atlas
  · intro e
    exact ((indexed_frameCutGeometry H cut low high listed).1 e).background.trans
      (cut.background.trans V.background.symm)
  · intro e
    exact ((indexed_frameCutGeometry H cut low high listed).1 e).logarithm.trans
      (cut.logarithm.trans V.logarithm.symm)

#print axioms indexedFrameCutNativeOldSymbols

end Hilbert16.CleanRoom.Series
