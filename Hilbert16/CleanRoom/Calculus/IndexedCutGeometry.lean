import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.IndexedListedLaw
import Hilbert16.CleanRoom.Calculus.IndexedSolvedCutInputs
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SolvedSlotCharts
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The real cut of an indexed list on a sheet graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {wide : WideChart S.context} {square : WideSquare S wide} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  {V : ServedChart S.context} {near : ℕ → Set (ComplexSpace (n + q))} {order : ℕ}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}

/-- The selected occurrences give real graph inputs and lifts on their
cut using the common frame and the inclusion of its real room.
Source: `04-calculus.tex:197–241,663–694,905–953,1068–1105`. -/
theorem frameCutGeometry_of_occurrences (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core)
    (frame : ∀ e, FrameOf (raw 0).core (raw e).core)
    (inside : ∀ e, (raw 0).core.realDomain ⊆ (raw e).core.realDomain) :
    ∀ e y, y ∈ (frameCutRoom H cut).realDomain →
      let x := realOrdinaryGraphInput y ((frameCutRoom H cut).value y)
      x ∈ (raw e).core.realDomain ∧
        (raw e).core.realLift x = H.graph.erase ((frameCutRoom H cut).realLift y) := by
  obtain ⟨room, value, lift, common, _, _⟩ := frameCutRoom_spec H cut
  intro e y here
  refine ⟨inside e (common y here), ?_⟩
  have inGraph := room here
  rw [(frame e).lift, cut.lift, value, lift]
  exact (H.graph.real_lift y inGraph.1 inGraph.2).symm

#print axioms frameCutGeometry_of_occurrences

/-- The selected indexed occurrences give the common frame, real inputs
and lifts throughout the graph cut at their own served chart.
Source: `04-calculus.tex:197–241,663–694,905–953,1068–1105`. -/
theorem indexed_frameCutGeometry (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core) {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (listed : JointGrowth.Indexed.ListedOn ((V.restrict cut).atPower p low high) near order
      (fun e => (raw e).core)) :
    (∀ e, FrameOf (raw 0).core (raw e).core) ∧
      ∀ e y, y ∈ (frameCutRoom H cut).realDomain →
        let x := realOrdinaryGraphInput y ((frameCutRoom H cut).value y)
        x ∈ (raw e).core.realDomain ∧
          (raw e).core.realLift x = H.graph.erase ((frameCutRoom H cut).realLift y) := by
  exact ⟨listed.frameOf,
    frameCutGeometry_of_occurrences H cut listed.frameOf listed.realRoom_subset⟩

#print axioms indexed_frameCutGeometry

/-- The selected occurrences form solved members on the real cut of the
original sheet graph, with the original free lifts.
Source: `04-calculus.tex:197–241,663–694,905–953,1018–1105`. -/
def frameCutMembers_of_occurrences (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core)
    (frame : ∀ e, FrameOf (raw 0).core (raw e).core)
    (contains : ∀ e, (raw 0).core.realDomain ⊆ (raw e).core.realDomain)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) :
    let geometry := frameCutGeometry_of_occurrences H cut frame contains
    let room := frameCutRoom H cut
    let head := seriesCore H.graph room H.markPath (raw 0).core (clean 0) (positive 0)
      (fun y hy => (geometry 0 y hy).1) (fun y hy => (geometry 0 y hy).2)
    SolvedMembers H.graph (fun e => (frame e).atom) head := by
  let geometry := frameCutGeometry_of_occurrences H cut frame contains
  refine {
    room := frameCutRoom H cut
    Mark := Option (ℂ → Fin k → ℂ)
    path := H.markPath
    clean := clean
    positive := positive
    inside := fun e y hy => (geometry e y hy).1
    marks := fun e y hy => (geometry e y hy).2
    tag := tag
    direction := direction
    backgroundAtlas := ?_
    background := ?_
    logarithm := ?_
    realLift := rfl
    freeDomain := rfl }
  · intro e
    funext l
    exact labelAtlas_backgroundLabels H.graph ((frame e).backgroundAtlas.trans (frame 0).backgroundAtlas.symm) l
  · intro e
    show (fun sign (j l : Fin m) => (H.graph.atDepth sign j.castSucc).pullback H.graph.erase
        ((raw e).core.background sign j l)) = fun sign (j l : Fin m) =>
      (H.graph.atDepth sign j.castSucc).pullback H.graph.erase ((raw 0).core.background sign j l)
    rw [(frame e).background]
  · intro e
    show (fun sign (j l : Fin m) => (H.graph.atDepth sign j.castSucc).pullback H.graph.erase
        ((raw e).core.logarithm sign j l)) = fun sign (j l : Fin m) =>
      (H.graph.atDepth sign j.castSucc).pullback H.graph.erase ((raw 0).core.logarithm sign j l)
    rw [(frame e).logarithm]

#print axioms frameCutMembers_of_occurrences

/-- The selected indexed slots form solved members on the real cut of the
original sheet graph, with the original free lifts.
Source: `04-calculus.tex:197–241,663–694,905–953,1018–1105`. -/
def indexedFrameCutMembers (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core) {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (listed : JointGrowth.Indexed.ListedOn ((V.restrict cut).atPower p low high) near order
      (fun e => (raw e).core))
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) :
    let geometry := indexed_frameCutGeometry H cut low high listed
    let room := frameCutRoom H cut
    let head := seriesCore H.graph room H.markPath (raw 0).core (clean 0) (positive 0)
      (fun y hy => (geometry.2 0 y hy).1) (fun y hy => (geometry.2 0 y hy).2)
    SolvedMembers H.graph (fun e => (geometry.1 e).atom) head :=
  frameCutMembers_of_occurrences H cut listed.frameOf listed.realRoom_subset clean positive tag direction

#print axioms indexedFrameCutMembers

open Hilbert16.RetestCompatibility.DerivativePassive

/-- The central first-band atoms of the indexed cut are pulled slots with
one frame, the calculated arrays and the real cofinal room of the graph.
Source: `04-calculus.tex:197–241,905–953,998–1004,1018–1105`. -/
theorem frameCutCentralSlots_of_occurrences (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core)
    (frame : ∀ e, FrameOf (raw 0).core (raw e).core)
    (contains : ∀ e, (raw 0).core.realDomain ⊆ (raw e).core.realDomain)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b) :
    let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
    let Z := fun e => (members.atom lists e).core
    Stage.SharedFrame Z ∧ (∀ e, Stage.PulledSlot H.graph (raw e) (Z e)) ∧
      (∀ e, Stage.CalculatedScalar H.graph (raw e) (Z e)) ∧
      Stage.CalculatedBackgrounds H.graph (Z 0) ∧ Stage.RoomCofinal S.context (Z 0) := by
  let signed := frameCutMembers_of_occurrences H cut frame contains clean positive tag direction
  let members := signed.withOperandRoot true
  let geometry := frameCutGeometry_of_occurrences H cut frame contains
  have signedSlot (e : Fin v) : Stage.PulledSlot H.graph (raw e) (signed.core e) :=
    labelCore_slotOn H.graph (frameCutRoom H cut) (frameCutRoom_spec H cut).1 (frameCutRoom_spec H cut).2.1
      (frameCutRoom_spec H cut).2.2.1 (frameCutRoom_spec H cut).2.2.2.2.1 H.markPath (raw e)
      ((frame e).background.trans cut.background) ((frame e).logarithm.trans cut.logarithm)
      (scalarLabels H.graph (raw e).core.toPacketAtlas (clean e) (positive e)) (backgroundLabels H.graph (raw e).core)
      (fun sign j l => seriesLabels_zero _ _ H.graph ((raw e).core.background_positive l) sign j)
      (fun l => solvedArray_positive _ _ H.graph.ordinary ((raw e).core.background_positive l))
      (fun l sign j a h => seriesChildren_nonneg _ _ H.graph.ordinary ((raw e).core.background_positive l) sign j a h)
      (fun y hy => (geometry e y hy).1) (fun y hy => (geometry e y hy).2)
      (solvedArray_zero _ _ H.graph.ordinary) (fun sign ν below => solvedArray_leading _ _ H.graph.ordinary sign ν below)
  have centralSlot (e : Fin v) : Stage.PulledSlot H.graph (raw e) (members.core e) := by
    let slot := signedSlot e
    exact ⟨slot.central, slot.background, slot.logarithm, slot.lift, slot.room, slot.cofinal, slot.forget,
      slot.real, slot.zero, slot.leading⟩
  have scalar (e : Fin v) : Stage.CalculatedScalar H.graph (raw e) (members.core e) := rfl
  have background : Stage.CalculatedBackgrounds H.graph (members.core 0) := by
    intro l order
    change (pureGraphArray (retainedSymbols S.context S.contextData) H.graph.ordinary
      ((raw 0).core.backgroundAtlas l).tree 0).array = _
    rw [cut.backgroundAtlas]
  refine ⟨fun e => ⟨(members.atom lists e).backgroundAtlas_frame.trans
      (members.atom lists 0).backgroundAtlas_frame.symm,
      (members.atom lists e).logarithm_frame.trans (members.atom lists 0).logarithm_frame.symm, rfl⟩,
    fun e => listedCore_slot (centralSlot e) tag direction (lists e),
    fun e => listedCore_calculated (scalar e) tag direction (lists e),
    listedCore_backgrounds background tag direction (lists 0), (frameCutRoom_spec H cut).2.2.2.2.2⟩

#print axioms frameCutCentralSlots_of_occurrences

/-- The central first-band atoms of the indexed cut are pulled slots with
one frame, the calculated arrays and the real cofinal room of the graph.
Source: `04-calculus.tex:197–241,905–953,998–1004,1018–1105`. -/
theorem indexedFrameCutCentralSlots (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core) {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (listed : JointGrowth.Indexed.ListedOn ((V.restrict cut).atPower p low high) near order
      (fun e => (raw e).core))
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b) :
    let members := (indexedFrameCutMembers H cut low high listed clean positive tag direction).withOperandRoot true
    let Z := fun e => (members.atom lists e).core
    Stage.SharedFrame Z ∧ (∀ e, Stage.PulledSlot H.graph (raw e) (Z e)) ∧
      (∀ e, Stage.CalculatedScalar H.graph (raw e) (Z e)) ∧
      Stage.CalculatedBackgrounds H.graph (Z 0) ∧ Stage.RoomCofinal S.context (Z 0) :=
  frameCutCentralSlots_of_occurrences H cut listed.frameOf listed.realRoom_subset clean positive tag direction lists

#print axioms indexedFrameCutCentralSlots

open Set

/-- The selected graph's wide service carries the central frame of the
indexed cut, with the same path marks and the cut's exact real lift.
Source: `04-calculus.tex:90–127,223–241,623–652,905–1004`. -/
def frameCutServedChartOfWide_of_occurrences (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core)
    (frame : ∀ e, FrameOf (raw 0).core (raw e).core)
    (contains : ∀ e, (raw 0).core.realDomain ⊆ (raw e).core.realDomain)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
    (served : ServedChart H.wideChartCore) :
    let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
    ServedChart (members.atom lists 0).core := by
  let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
  let Z := (members.atom lists 0).core
  have background : Z.background = H.wideChartCore.background := by
    funext sign j l
    change (H.graph.atDepth sign j.castSucc).pullback H.graph.erase ((raw 0).core.background sign j l) =
      (H.graph.atDepth sign j.castSucc).pullback H.graph.erase (wide.chart.background sign j l)
    rw [cut.background, wide.background]
  have logarithm : Z.logarithm = H.wideChartCore.logarithm := by
    funext sign j l
    change (H.graph.atDepth sign j.castSucc).pullback H.graph.erase ((raw 0).core.logarithm sign j l) =
      (H.graph.atDepth sign j.castSucc).pullback H.graph.erase (wide.chart.logarithm sign j l)
    rw [cut.logarithm, wide.logarithm]
  have insideGraph : Z.realDomain ⊆ H.graph.realDomain := (frameCutRoom_spec H cut).1
  have insideWide : Z.realDomain ⊆ H.wideChartCore.realDomain := by
    intro y hy
    have here := insideGraph hy
    change packetOrdinaryInput y ∈ H.products.ordinary ∧ packetFreeInput y ∈ H.products.free at here
    rw [H.ordinary, H.free] at here
    exact ⟨here.1.1, here.2.2⟩
  have lift (y : Space (n + k)) (hy : y ∈ Z.realDomain) : Z.realLift y = H.wideChartCore.realLift y := by
    have here := insideGraph hy
    have source := H.graph.source_room y here.1 here.2
    change (frameCutRoom H cut).realLift y = (H.tag, none)
    rw [(frameCutRoom_spec H cut).2.2.1]
    change (S.context.realLift (realOrdinaryGraphInput y (H.branch.value y)), none) = (H.tag, none)
    rw [H.tagged y source]
  exact ServedChart.ofFrame served background logarithm insideWide lift

#print axioms frameCutServedChartOfWide_of_occurrences

/-- The selected graph's wide service carries the central frame of the
indexed cut, with the same path marks and the cut's exact real lift.
Source: `04-calculus.tex:90–127,223–241,623–652,905–1004`. -/
def indexedFrameCutServedChartOfWide (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core) {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (listed : JointGrowth.Indexed.ListedOn ((V.restrict cut).atPower p low high) near order
      (fun e => (raw e).core))
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
    (served : ServedChart H.wideChartCore) :
    let members := (indexedFrameCutMembers H cut low high listed clean positive tag direction).withOperandRoot true
    ServedChart (members.atom lists 0).core :=
  frameCutServedChartOfWide_of_occurrences H cut listed.frameOf listed.realRoom_subset clean positive tag direction lists served

#print axioms indexedFrameCutServedChartOfWide

end Hilbert16.CleanRoom.Series
