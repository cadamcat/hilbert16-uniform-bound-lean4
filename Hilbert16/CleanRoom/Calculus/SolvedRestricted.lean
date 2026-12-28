import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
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
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabelGerms
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SeriesLeafCopies
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCutRoom
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.Calculus.SolvedMemberLaws
import Hilbert16.CleanRoom.Calculus.SolvedMemberReads
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedRegime
import Hilbert16.CleanRoom.Calculus.SolvedServedBridge
import Hilbert16.CleanRoom.Calculus.SymbolRawsAtMarks
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Store
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The solved list of an old list over a restricted frame

An old list may be listed over the served chart of the context restricted to the frame of its first member, whose room
may be smaller than that of the context. Its members are solved on the room of the graph cut to that frame: there the
graph inputs lie in the room of every member, the targets and regimes of the context enter it, and the backgrounds,
logarithms and real lift of the members are those of the context through the restriction. So the solve of the members
over a frame which restricts the context gives the solved list on the cut room, from the same kind of inputs as over the
context: a served chart of the first slot with its service in one neighbourhood and its rooms below one ceiling, the
estimates and columns of the old answers, and the readings of the graph at the marks.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,210–241,623–694,795–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
  Hilbert16.CleanRoom.JointGrowth
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

section Slot

variable {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} (G : LiftedImplicitGraph S R B)

/-- A pull by label of an old scalar with the backgrounds and logarithms of the context, on a room of the graph inside
the room of the graph, with its branch and lifts, which the targets of the context reach for refined requests, is a
pulled slot. Source: `04-calculus.tex:210–241,905–953,1068–1105`. -/
theorem labelCore_slotOn (D : PullRoom G) (room : D.realDomain ⊆ G.realDomain) (value : D.value = B.value)
    (liftD : D.realLift = G.realLift)
    (cofinal : ∀ O : PacketRequest m (n + q) k (Fin.append b u), ∃ O' : PacketRequest m (n + q) k (Fin.append b u),
      O.Refines O' ∧ ∀ T : PacketTargets S.context O', ∀ᶠ a in atTop, eraseGraphState (T.point a) ∈ D.realDomain)
    {Mark : Type} (path : G.Lift → Mark) (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (background : Q.core.background = S.context.background) (logarithm : Q.core.logarithm = S.context.logarithm)
    (Φ : LabelFunctions G Q.core.toPacketAtlas) (Ψ : ∀ l, LabelFunctions G (Q.core.backgroundAtlas l))
    (zero : ∀ sign (j l : Fin m), (Ψ l).raw sign ⟨j.castSucc, 0⟩ = (Q.core.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩)
    (positive : ∀ l, (Ψ l).tree.array.IsPositive)
    (nonnegative : ∀ l sign (j : Fin m) a, a ∈ (Ψ l).tree.children sign j 0 → 0 ≤ a)
    (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ Q.core.realDomain)
    (marks : ∀ y ∈ D.realDomain, Q.core.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
    (zeroTree : Q.core.tree.array.IsZero → Φ.tree.array.IsZero)
    (leading : ∀ sign ν, (∀ μ, μ < ν → (Q.core.tree.array sign).coeff μ = 0) →
      (∀ μ, μ < ν → (Φ.tree.array sign).coeff μ = 0) ∧
        (Φ.tree.array sign).coeff ν = G.ordinary.pullback ((Q.core.tree.array sign).coeff ν)) :
    PulledSlot G Q (labelCore G D path Q.core Φ Ψ zero positive nonnegative inside marks) where
  central := LocalLiftedInclusion.self _
  background sign band l := by
    show LocalLiftedInclusion ((G.atDepth sign band.castSucc).pullback G.erase (Q.core.background sign band l)) _
    rw [background]
    exact LocalLiftedInclusion.self _
  logarithm sign band l := by
    show LocalLiftedInclusion ((G.atDepth sign band.castSucc).pullback G.erase (Q.core.logarithm sign band l)) _
    rw [logarithm]
    exact LocalLiftedInclusion.self _
  lift := liftD
  room := room
  cofinal := cofinal
  forget := ⟨Prod.fst, fun _ => rfl⟩
  real y hy := by
    have hv : D.value y = B.value y := congrFun value y
    have hx := inside y hy
    rw [hv] at hx
    refine ⟨hx, ?_, ?_⟩
    · change Q.core.realFunction (realOrdinaryGraphInput y (D.value y)) = _
      rw [hv, ← Q.core.realFunction_identity _ hx, Q.actual]
    · change Q.core.realScaleFunction (realOrdinaryGraphInput y (D.value y)) = _
      rw [hv]
      funext i
      rw [RealPacketField.scale, dif_pos hx]
      exact Q.core.realScale_identity _ hx i
  zero := zeroTree
  leading := leading

end Slot

section Listed

variable {C : PacketCore Tag F (n + q) (Fin.append b u)} {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {V' : ServedChart C} {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ}

/-- The members of a list with the law of a finite list over a served chart of a frame have that frame. -/
theorem frameOfListedOn (listed : ListedOn V' near₀ order₀ fun e => (raw e).core) (e : Fin v) :
    FrameOf C (raw e).core := by
  obtain ⟨t, Y, index, same, -, -⟩ := listed
  have h : (Y (index e)).core = (raw e).core := same e
  rw [← h]
  exact FrameOf.ofAtom _

/-- The members of a list with the law of a finite list over a served chart of a frame have the law of the finite list
of them. -/
theorem lawOfListedOn (listed : ListedOn V' near₀ order₀ fun e => (raw e).core) :
    FiniteListLaw V' near₀ order₀ fun e => (frameOfListedOn listed e).atom := by
  have key (frame : ∀ e, FrameOf C (raw e).core) : FiniteListLaw V' near₀ order₀ fun e => (frame e).atom := by
    obtain ⟨t, Y, index, same, -, law⟩ := listed
    have atoms : (fun e => (frame e).atom) = fun e => Y (index e) :=
      funext fun e => FrameAtom.eq_of_core (same e).symm
    rw [atoms]
    exact law.select index
  exact key (frameOfListedOn listed)

/-- The members of a list with the law of a finite list over a served chart of a frame hold the room of the frame. -/
theorem roomOfListedOn (listed : ListedOn V' near₀ order₀ fun e => (raw e).core) (e : Fin v) :
    C.realDomain ⊆ (raw e).core.realDomain := by
  obtain ⟨t, Y, index, same, room, -⟩ := listed
  have h : (Y (index e)).core = (raw e).core := same e
  rw [← h]
  exact room (index e)

end Listed

/-- A scalar read at the marks over the restriction of a served chart is read at the marks over the chart: a seed of
the frame gives a seed of the restricted frame with the same lifts. -/
theorem readsAtMarks_unrestrict {T₁ : Type} {C D : PacketCore T₁ F (n + q) (Fin.append b u)} {V : ServedChart C}
    (cut : PacketRestriction C D) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → T₁} {K : PacketCore T₁ F (n + q) (Fin.append b u)}
    (reads : ReadsAtMarks (V.restrict cut).carrier mark K) : ReadsAtMarks V.carrier mark K := by
  intro W ι A angular carried seed
  exact reads A angular carried fun i => flagOfFrame cut.background cut.logarithm (seed i)

variable {W : WideChart S.context} {Xw : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  (H : SheetGraph Xw L weight)

section Cut

variable {Ko : PacketCore Tag F (n + q) (Fin.append b u)} (frameCut : PacketRestriction S.context Ko)

/-- The room of the graph cut to a frame which restricts the context. -/
def frameCutRoom : PullRoom H.graph :=
  (SheetGraph.exists_cutRoom H frameCut).choose

theorem frameCutRoom_spec :
    (frameCutRoom H frameCut).realDomain ⊆ H.graph.realDomain ∧ (frameCutRoom H frameCut).value = H.branch.value ∧
      (frameCutRoom H frameCut).realLift = H.graph.realLift ∧
      (∀ y ∈ (frameCutRoom H frameCut).realDomain,
        realOrdinaryGraphInput y ((frameCutRoom H frameCut).value y) ∈ Ko.realDomain) ∧
      (∀ O : PacketRequest m (n + q) k (Fin.append b u), ∃ O' : PacketRequest m (n + q) k (Fin.append b u),
        O.Refines O' ∧ ∀ T : PacketTargets S.context O', ∀ᶠ a in atTop,
          eraseGraphState (T.point a) ∈ (frameCutRoom H frameCut).realDomain) ∧
      ∀ A : PacketRegimeWitness S.context, ∀ᶠ a in atTop,
        eraseGraphState (A.point a) ∈ (frameCutRoom H frameCut).realDomain :=
  (SheetGraph.exists_cutRoom H frameCut).choose_spec

end Cut

section Members

variable [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)} {V : ServedChart S.context}
  {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ} (frameCut : PacketRestriction S.context (raw 0).core)
  (listed : ListedOn (V.restrict frameCut) near₀ order₀ fun e => (raw e).core)

include listed

/-- On the cut room the graph inputs lie in the room of every member of a list over the restricted chart. -/
theorem frameCutInside (e : Fin v) : ∀ y ∈ (frameCutRoom H frameCut).realDomain,
    realOrdinaryGraphInput y ((frameCutRoom H frameCut).value y) ∈ (raw e).core.realDomain :=
  fun y hy => roomOfListedOn listed e ((frameCutRoom_spec H frameCut).2.2.2.1 y hy)

/-- On the cut room the members read the lifts of the graph. -/
theorem frameCutMarks (e : Fin v) : ∀ y ∈ (frameCutRoom H frameCut).realDomain,
    (raw e).core.realLift (realOrdinaryGraphInput y ((frameCutRoom H frameCut).value y)) =
      H.graph.erase ((frameCutRoom H frameCut).realLift y) := by
  intro y hy
  obtain ⟨room, value, lift, -⟩ := frameCutRoom_spec H frameCut
  have inRoom := room hy
  rw [(frameOfListedOn listed e).lift, frameCut.lift, value, lift]
  exact (H.graph.real_lift y inRoom.1 inRoom.2).symm

variable (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)

include clean positive

/-- The solved slot of a member over the cut room, with the paths of the marks of the graph. -/
def frameCutSlot (e : Fin v) : PacketCore H.graph.Lift F n b :=
  seriesCore H.graph (frameCutRoom H frameCut) H.markPath (raw e).core (clean e) (positive e)
    (frameCutInside H frameCut listed e) (frameCutMarks H frameCut listed e)

/-- The solved slot of a member over the cut room is a pulled slot.
Source: `04-calculus.tex:210–241,905–953,1068–1105`. -/
theorem frameCutSlot_slot (e : Fin v) : PulledSlot H.graph (raw e) (frameCutSlot H frameCut listed clean positive e) :=
  labelCore_slotOn H.graph (frameCutRoom H frameCut) (frameCutRoom_spec H frameCut).1 (frameCutRoom_spec H frameCut).2.1
    (frameCutRoom_spec H frameCut).2.2.1 (frameCutRoom_spec H frameCut).2.2.2.2.1 H.markPath (raw e)
    ((frameOfListedOn listed e).background.trans frameCut.background)
    ((frameOfListedOn listed e).logarithm.trans frameCut.logarithm)
    (scalarLabels H.graph (raw e).core.toPacketAtlas (clean e) (positive e)) (backgroundLabels H.graph (raw e).core)
    (fun sign j l => seriesLabels_zero _ _ H.graph ((raw e).core.background_positive l) sign j)
    (fun l => solvedArray_positive _ _ H.graph.ordinary ((raw e).core.background_positive l))
    (fun l sign j a h => seriesChildren_nonneg _ _ H.graph.ordinary ((raw e).core.background_positive l) sign j a h)
    (frameCutInside H frameCut listed e) (frameCutMarks H frameCut listed e) (solvedArray_zero _ _ H.graph.ordinary)
    fun sign ν below => solvedArray_leading _ _ H.graph.ordinary sign ν below

/-- The arrays of the backgrounds of the first solved slot over the cut room are the calculated ones.
Source: `04-calculus.tex:233–236,1068–1076`. -/
theorem frameCutSlot_backgrounds : CalculatedBackgrounds H.graph (frameCutSlot H frameCut listed clean positive 0) :=
  fun l _ => by
    change (pureGraphArray (retainedSymbols S.context S.contextData) H.graph.ordinary
      ((raw 0).core.backgroundAtlas l).tree 0).array = _
    rw [frameCut.backgroundAtlas]

/-- The solved slots of the members over the cut room are solved members, with the frame of the first slot.
Source: `04-calculus.tex:210–241,905–1004,1018–1105`. -/
def frameCutMembers (tag : H.graph.Lift) (direction : Fin (n + k)) :
    SolvedMembers H.graph (fun e => (frameOfListedOn listed e).atom) (frameCutSlot H frameCut listed clean positive 0) where
  room := frameCutRoom H frameCut
  Mark := Option (ℂ → Fin k → ℂ)
  path := H.markPath
  clean := clean
  positive := positive
  inside := frameCutInside H frameCut listed
  marks := frameCutMarks H frameCut listed
  tag := tag
  direction := direction
  backgroundAtlas e := by
    funext l
    exact labelAtlas_backgroundLabels H.graph
      ((frameOfListedOn listed e).backgroundAtlas.trans (frameOfListedOn listed 0).backgroundAtlas.symm) l
  background e := by
    show (fun sign (j l : Fin m) => (H.graph.atDepth sign j.castSucc).pullback H.graph.erase
        ((raw e).core.background sign j l)) = fun sign (j l : Fin m) =>
      (H.graph.atDepth sign j.castSucc).pullback H.graph.erase ((raw 0).core.background sign j l)
    rw [(frameOfListedOn listed e).background]
  logarithm e := by
    show (fun sign (j l : Fin m) => (H.graph.atDepth sign j.castSucc).pullback H.graph.erase
        ((raw e).core.logarithm sign j l)) = fun sign (j l : Fin m) =>
      (H.graph.atDepth sign j.castSucc).pullback H.graph.erase ((raw 0).core.logarithm sign j l)
    rw [(frameOfListedOn listed e).logarithm]
  realLift := rfl
  freeDomain := rfl

end Members

/-- **The solved list of an old list over the restricted chart, on the cut room of the graph.** The answers of the old
list and the readings of the members come from its law over the restricted chart, those of the equations and context
from the members which carry them, and the regime and the cofinal room from the cut. The readings of the context
give those of its owning symbols. The served chart of the first slot with its service and one ceiling, the estimates
and columns of the answers, and the readings of the graph at the marks are inputs.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,210–241,623–694,795–1105`. -/
theorem restrictedSolvedList_ofCut [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    {V : ServedChart S.context} {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ}
    (frameCut : PacketRestriction S.context (raw 0).core)
    (listed : ListedOn (V.restrict frameCut) near₀ order₀ fun e => (raw e).core) (carries : CarriesEquations P raw)
    (hasContext : CarriesContext S raw)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k))
    (V' : ServedChart (frameCutSlot H frameCut listed clean positive 0)) (branch : Space (n + k) → Space q)
    {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : (fun j => (b j : ℂ)) ∈ near)
    (estimates : ∀ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
      (A₀ : ListAnswers (V.restrict frameCut) (fun e => (frameOfListedOn listed e).atom) g),
        ∃ (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v), SolvedEstimates (frameCut := frameCut) A₀
          (frameCutMembers H frameCut listed clean positive tag direction) V' branch near g' kept)
    (columns : ∀ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
      (A₀ : ListAnswers (V.restrict frameCut) (fun e => (frameOfListedOn listed e).atom) g),
        SolvedColumns (frameCut := frameCut) A₀ V' branch)
    (service : RoomService V' near) (one : OneCeilingRooms V' near) (order : ℕ)
    (solved : SolvedReadsAtMarks H.graph V V') : Nonempty (SolvedList H.graph raw) := by
  have law := lawOfListedOn listed
  have reads (e : Fin v) : ReadsAtMarks V.carrier V.mark (raw e).core :=
    readsAtMarks_unrestrict frameCut (law.reads.2 e)
  have context : ReadsAtMarks V.carrier V.mark S.context := contextRead_of_carries (V := V) hasContext reads
  obtain ⟨g, -, ⟨A₀⟩⟩ := law.answered
  obtain ⟨g', kept, est⟩ := estimates g A₀
  have regime := (frameCutRoom_spec H frameCut).2.2.2.2.2
  let X := frameCutMembers H frameCut listed clean positive tag direction
  refine SolvedMembers.solvedList_ofReads (frameCut := frameCut) A₀ X V' branch opened contains est (columns g A₀)
    est.shape (frameCutSlot_slot H frameCut listed clean positive) (fun _ _ => rfl)
    (frameCutSlot_backgrounds H frameCut listed clean positive) service one order
    (fun l => labelAtlas_marksFree _ H.terminal_copies fun sign ν => scalarLabels_leaf_copies
      ((raw 0).core.backgroundAtlas l) sign H.graph true (fun _ => (raw 0).core.background_positive l) ν)
    (fun _ => subset_rfl) H.terminal_copies
    (fun e sign ν => scalarLabels_leaf_copies (raw e).core.toPacketAtlas sign H.graph (clean e) (positive e) ν)
    solved context (equationsRead_of_carries (V := V) carries reads) (functionsReadAtMarks_symbolRaws V context) reads
    (fun e => scalarLabels_readAt H.graph (raw e).core (clean e) (positive e))
    (fun lists e plan => X.coherent_ofSheet H (fun _ _ same => same) lists e order plan) (fun lists => ?_)
    (fun lists A => regime A)
  obtain ⟨_, _, witness, _⟩ := regimeAt_erased S.contextData.regime (X.atom lists 0).core (regime _)
  exact ⟨witness⟩

/-- What the solved list of an old list over the restricted chart asks on the cut room of the graph beside the law of
the old list: a served chart of the first slot with its service in one neighbourhood and its rooms below one ceiling;
the estimates and the columns of the old answers and the readings of the graph at the marks.
Source: `04-calculus.tex:34–77,90–158,210–241,623–694,795–1105`. -/
def RestrictedSolvedListInputs [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    {V : ServedChart S.context} {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ}
    (frameCut : PacketRestriction S.context (raw 0).core)
    (listed : ListedOn (V.restrict frameCut) near₀ order₀ fun e => (raw e).core) : Prop :=
  ∃ (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (V' : ServedChart (frameCutSlot H frameCut listed clean positive 0)) (near : Set (ComplexSpace n)) (tag : H.graph.Lift)
    (direction : Fin (n + k)) (branch : Space (n + k) → Space q),
    IsOpen near ∧ (fun j => (b j : ℂ)) ∈ near ∧ RoomService V' near ∧ OneCeilingRooms V' near ∧
    (∀ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
      (A₀ : ListAnswers (V.restrict frameCut) (fun e => (frameOfListedOn listed e).atom) g),
        ∃ (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v), SolvedEstimates (frameCut := frameCut) A₀
          (frameCutMembers H frameCut listed clean positive tag direction) V' branch near g' kept) ∧
    (∀ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
      (A₀ : ListAnswers (V.restrict frameCut) (fun e => (frameOfListedOn listed e).atom) g),
        SolvedColumns (frameCut := frameCut) A₀ V' branch) ∧
    SolvedReadsAtMarks H.graph V V'

/-- **The named open of the restricted solve from its inputs.** An old list over the restricted chart which carries the
equations and context has its solved list on the graph when it has the inputs on the cut room.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,210–241,623–694,795–1105`. -/
theorem restrictedSolvedList_ofInputs [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    {V : ServedChart S.context} {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ}
    (frameCut : PacketRestriction S.context (raw 0).core)
    (listed : ListedOn (V.restrict frameCut) near₀ order₀ fun e => (raw e).core) (carries : CarriesEquations P raw)
    (hasContext : CarriesContext S raw)
    (inputs : RestrictedSolvedListInputs H frameCut listed) : RestrictedSolvedList H frameCut listed := by
  obtain ⟨clean, positive, V', near, tag, direction, branch, opened, contains, service, one, estimates, columns, solved⟩ := inputs
  exact restrictedSolvedList_ofCut H frameCut listed carries hasContext clean positive tag direction V' branch opened contains
    estimates columns service one 0 solved

#print axioms labelCore_slotOn
#print axioms readsAtMarks_unrestrict
#print axioms frameOfListedOn
#print axioms lawOfListedOn
#print axioms roomOfListedOn
#print axioms frameCutRoom_spec
#print axioms frameCutInside
#print axioms frameCutMarks
#print axioms frameCutSlot_slot
#print axioms frameCutSlot_backgrounds
#print axioms frameCutMembers
#print axioms restrictedSolvedList_ofCut
#print axioms restrictedSolvedList_ofInputs

end Hilbert16.CleanRoom.Series
