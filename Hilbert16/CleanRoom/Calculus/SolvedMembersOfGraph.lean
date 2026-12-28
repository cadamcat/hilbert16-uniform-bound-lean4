import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabelGerms
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SeriesLeafCopies
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.Calculus.SolvedMemberLaws
import Hilbert16.CleanRoom.Calculus.SolvedMemberReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The solved members over the room of the graph

Old scalars with the frame of the context are scalars over its frame; only the first of a list need restrict the
context. Their solved slots over the room of the graph, with the paths of the marks of the graph, are pulled slots:
the backgrounds and the logarithms of every slot are those of the context pulled back along the sheets. They are solved
members with the frame of the first slot. Over this room the members' paths are those of the graph, their room is the
room of the graph, the first member lies in the frame, and the slots, their calculated arrays and backgrounds are those
of the solved slots. So these members give their solved list from the remaining inputs of the solve, and a list with
the law of a finite list over the old chart gives its answers and its readings at the marks.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:90–158,210–241,663–694,905–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- A core with the frame of another: one background chart, the backgrounds, the logarithms, the real lift and the free
room. -/
structure FrameOf (C D : PacketCore Tag F (n + q) (Fin.append b u)) : Prop where
  backgroundAtlas : D.backgroundAtlas = C.backgroundAtlas
  background : D.background = C.background
  logarithm : D.logarithm = C.logarithm
  lift : D.realLift = C.realLift
  free : D.freeDomain = C.freeDomain

/-- A core with the frame of another is a scalar over its frame. -/
def FrameOf.atom {C D : PacketCore Tag F (n + q) (Fin.append b u)} (h : FrameOf C D) : FrameAtom C :=
  ⟨D, h.backgroundAtlas, h.background, h.logarithm, h.lift, h.free⟩

/-- A scalar over a frame has the frame. -/
theorem FrameOf.ofAtom {C : PacketCore Tag F (n + q) (Fin.append b u)} (a : FrameAtom C) : FrameOf C a.core :=
  ⟨a.backgroundAtlas_frame, a.background_frame, a.logarithm_frame, a.realLift_frame, a.freeDomain_frame⟩

/-- Scalars over one frame are equal when their cores are. -/
theorem FrameAtom.eq_of_core {T : Type} {m' n' k' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    {C : PacketCore T F' n' b'} {a a' : FrameAtom C} (h : a.core = a'.core) : a = a' := by
  cases a
  cases a'
  cases h
  rfl

/-- A pull by label of an old scalar with the frame of the context, on the room of the graph, is a pulled slot when
its tree starts as the old one. Source: `04-calculus.tex:210–241,905–953,1068–1105`. -/
theorem labelCore_slotOfFrame {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
    (G : LiftedImplicitGraph S R B) {Mark : Type} (path : G.Lift → Mark)
    (Q : RealPacketField Tag F (n + q) (Fin.append b u)) (frame : FrameOf S.context Q.core)
    (Φ : LabelFunctions G Q.core.toPacketAtlas) (Ψ : ∀ l, LabelFunctions G (Q.core.backgroundAtlas l))
    (zero : ∀ sign (j l : Fin m), (Ψ l).raw sign ⟨j.castSucc, 0⟩ = (Q.core.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩)
    (positive : ∀ l, (Ψ l).tree.array.IsPositive)
    (nonnegative : ∀ l sign (j : Fin m) a, a ∈ (Ψ l).tree.children sign j 0 → 0 ≤ a)
    (inside : ∀ y ∈ G.realDomain, realOrdinaryGraphInput y (B.value y) ∈ Q.core.realDomain)
    (zeroTree : Q.core.tree.array.IsZero → Φ.tree.array.IsZero)
    (leading : ∀ sign ν, (∀ μ, μ < ν → (Q.core.tree.array sign).coeff μ = 0) →
      (∀ μ, μ < ν → (Φ.tree.array sign).coeff μ = 0) ∧
        (Φ.tree.array sign).coeff ν = G.ordinary.pullback ((Q.core.tree.array sign).coeff ν)) :
    PulledSlot G Q (labelCore G (graphPullRoom G) path Q.core Φ Ψ zero positive nonnegative inside fun y hy => by
      rw [frame.lift]; exact (G.real_lift y hy.1 hy.2).symm) where
  central := LocalLiftedInclusion.self _
  background sign band l := by
    show LocalLiftedInclusion ((G.atDepth sign band.castSucc).pullback G.erase (Q.core.background sign band l)) _
    rw [frame.background]
    exact LocalLiftedInclusion.self _
  logarithm sign band l := by
    show LocalLiftedInclusion ((G.atDepth sign band.castSucc).pullback G.erase (Q.core.logarithm sign band l)) _
    rw [frame.logarithm]
    exact LocalLiftedInclusion.self _
  lift := rfl
  room := subset_rfl
  cofinal O := by
    obtain ⟨O', fit, targets⟩ := G.cofinal O
    exact ⟨O', fit, fun t => targets t⟩
  forget := ⟨Prod.fst, fun _ => rfl⟩
  real y hy := by
    have hx := inside y hy
    refine ⟨hx, ?_, ?_⟩
    · change Q.core.realFunction (realOrdinaryGraphInput y (B.value y)) = _
      rw [← Q.core.realFunction_identity _ hx, Q.actual]
    · change Q.core.realScaleFunction (realOrdinaryGraphInput y (B.value y)) = _
      funext i
      rw [RealPacketField.scale, dite_eq_left hx]
      exact Q.core.realScale_identity _ hx i
  zero := zeroTree
  leading := leading

/-- The backgrounds of two cores with one background chart are pulled by label to one atlas. -/
theorem labelAtlas_backgroundLabels {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
    (G : LiftedImplicitGraph S R B) {C D : PacketCore Tag F (n + q) (Fin.append b u)}
    (h : C.backgroundAtlas = D.backgroundAtlas) (l : Fin m) :
    labelAtlas G (backgroundLabels G C l) = labelAtlas G (backgroundLabels G D l) := by
  have key : ∀ (A A' : PacketAtlas Tag F (n + q) (Fin.append b u)) (hA : true = true → A.tree.array.IsPositive)
      (hA' : true = true → A'.tree.array.IsPositive), A = A' →
      labelAtlas G (scalarLabels G A true hA) = labelAtlas G (scalarLabels G A' true hA') := by
    rintro A _ hA hA' rfl
    rfl
  exact key _ _ _ _ (congrFun h l)

variable {W : WideChart S.context} {Xw : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  (H : SheetGraph Xw L weight)

section Members

variable {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  (frame : ∀ e, FrameOf S.context (raw e).core) (clean : Fin v → Bool)
  (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
  (inside : ∀ e, ∀ y ∈ H.graph.realDomain, realOrdinaryGraphInput y (H.branch.value y) ∈ (raw e).core.realDomain)

/-- The solved slot of an old scalar over the room of the graph, with the paths of the marks of the graph. -/
def memberSlot (e : Fin v) : PacketCore H.graph.Lift F n b :=
  seriesCore H.graph (graphPullRoom H.graph) H.markPath (raw e).core (clean e) (positive e) (inside e) fun y hy => by
    rw [(frame e).lift]
    exact (H.graph.real_lift y hy.1 hy.2).symm

/-- The solved slot of an old scalar with the frame of the context is a pulled slot.
Source: `04-calculus.tex:210–241,905–953,1068–1105`. -/
theorem memberSlot_slot (e : Fin v) : PulledSlot H.graph (raw e) (memberSlot H frame clean positive inside e) :=
  labelCore_slotOfFrame H.graph H.markPath (raw e) (frame e)
    (scalarLabels H.graph (raw e).core.toPacketAtlas (clean e) (positive e)) (backgroundLabels H.graph (raw e).core)
    (fun sign j l => seriesLabels_zero _ _ H.graph ((raw e).core.background_positive l) sign j)
    (fun l => solvedArray_positive _ _ H.graph.ordinary ((raw e).core.background_positive l))
    (fun l sign j a h => seriesChildren_nonneg _ _ H.graph.ordinary ((raw e).core.background_positive l) sign j a h)
    (inside e) (solvedArray_zero _ _ H.graph.ordinary) fun sign ν below => solvedArray_leading _ _ H.graph.ordinary sign ν below

/-- The arrays of the backgrounds of the first solved slot are the calculated ones.
Source: `04-calculus.tex:233–236,1068–1076`. -/
theorem memberSlot_backgrounds [NeZero v] : CalculatedBackgrounds H.graph (memberSlot H frame clean positive inside 0) :=
  fun l _ => by
    change (pureGraphArray (retainedSymbols S.context S.contextData) H.graph.ordinary
      ((raw 0).core.backgroundAtlas l).tree 0).array = _
    rw [(frame 0).backgroundAtlas]

/-- The solved slots of old scalars with the frame of the context are solved members over the room of the graph, with
the frame of the first slot. Source: `04-calculus.tex:210–241,905–1004,1018–1105`. -/
def graphMembers [NeZero v] (tag : H.graph.Lift) (direction : Fin (n + k)) :
    SolvedMembers H.graph (fun e => (frame e).atom) (memberSlot H frame clean positive inside 0) where
  room := graphPullRoom H.graph
  Mark := Option (ℂ → Fin k → ℂ)
  path := H.markPath
  clean := clean
  positive := positive
  inside := inside
  marks e y hy := by
    change (raw e).core.realLift _ = _
    rw [(frame e).lift]
    exact (H.graph.real_lift y hy.1 hy.2).symm
  tag := tag
  direction := direction
  backgroundAtlas e := by
    funext l
    exact labelAtlas_backgroundLabels H.graph ((frame e).backgroundAtlas.trans (frame 0).backgroundAtlas.symm) l
  background e := by
    show (fun sign (j l : Fin m) => (H.graph.atDepth sign j.castSucc).pullback H.graph.erase
        ((raw e).core.background sign j l)) = fun sign (j l : Fin m) =>
      (H.graph.atDepth sign j.castSucc).pullback H.graph.erase ((raw 0).core.background sign j l)
    rw [(frame e).background, (frame 0).background]
  logarithm e := by
    show (fun sign (j l : Fin m) => (H.graph.atDepth sign j.castSucc).pullback H.graph.erase
        ((raw e).core.logarithm sign j l)) = fun sign (j l : Fin m) =>
      (H.graph.atDepth sign j.castSucc).pullback H.graph.erase ((raw 0).core.logarithm sign j l)
    rw [(frame e).logarithm, (frame 0).logarithm]
  realLift := rfl
  freeDomain := rfl

end Members

/-- The solved list of old scalars with the frame of the context, from their solved slots over the room of the graph.
The paths, the room, the frame, the slots, their calculated arrays and backgrounds are those of the solved slots, and
the terminal raw functions of the backgrounds of the frame do not depend on the mark; the
service of the solved chart, where the lead of the old laws enters, one ceiling, the estimates and columns of the
answers, the readings of the graph, the context, the equations and the old scalars, and the owning derivative symbols
read at the old marks stay premises; the labels of the old scalars are read where these are. Source: `03-separation.tex:78–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,90–158,210–241,663–694,795–1105`. -/
theorem solvedList_ofGraph [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    (frame : ∀ e, FrameOf S.context (raw e).core) (clean : Fin v → Bool)
    (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (inside : ∀ e, ∀ y ∈ H.graph.realDomain, realOrdinaryGraphInput y (H.branch.value y) ∈ (raw e).core.realDomain)
    (tag : H.graph.Lift) (direction : Fin (n + k)) {V : ServedChart S.context}
    {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
    (A₀ : ListAnswers V (fun e => (frame e).atom) g)
    (V' : ServedChart (memberSlot H frame clean positive inside 0)) (branch : Space (n + k) → Space q)
    {near : Set (ComplexSpace n)} (opened : IsOpen near)
    (contains : (fun j => (b j : ℂ)) ∈ near) {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates (frameCut := PacketRestriction.refl S.context) A₀ (graphMembers H frame clean positive inside tag direction) V' branch near
      g' kept)
    (columns : SolvedColumns (frameCut := PacketRestriction.refl S.context) A₀ V' branch)
    (service : RoomService V' near) (one : OneCeilingRooms V' near) (order : ℕ)
    (solved : SolvedReadsAtMarks H.graph V V')
    (context : ReadsAtMarks V.carrier V.mark S.context) (equations : ∀ r, ReadsAtMarks V.carrier V.mark (P.equation r))
    (oldReads : ∀ e, ReadsAtMarks V.carrier V.mark (raw e).core)
    (symbols : FunctionsReadAtMarks V.carrier V.mark (symbolRaws S)) :
    Nonempty (SolvedList H.graph raw) :=
  SolvedMembers.solvedList_ofSheet (frameCut := PacketRestriction.refl S.context) H A₀ (graphMembers H frame clean positive inside tag direction) V' branch
    opened contains estimates columns estimates.shape (memberSlot_slot H frame clean positive inside)
    (fun _ _ => rfl) (memberSlot_backgrounds H frame clean positive inside)
    service one order
    (fun l => labelAtlas_marksFree _ H.terminal_copies fun sign ν => scalarLabels_leaf_copies
      ((raw 0).core.backgroundAtlas l) sign H.graph true (fun _ => (raw 0).core.background_positive l) ν)
    (fun _ => subset_rfl) (fun _ _ same => same) subset_rfl solved context
    equations symbols oldReads fun e => scalarLabels_readAt H.graph (raw e).core (clean e) (positive e)

section Recut

variable {T : Type} {m' n' k' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'} {K : PacketCore T F' n' b'}
  {U : Set (Space n')} {U' : Set (Space k')} {inside : Inside K U U'}

/-- A recut core has the raw functions, the backgrounds and the logarithms of the core, so the same germs. -/
theorem SameGerms.of_recut {sign : Bool} {j : Fin m'} {t t' : T} {y : ComplexSpace (n' + k')}
    (same : SameGerms (recut K U U' inside) sign j t t' y) : SameGerms K sign j t t' y :=
  ⟨same.raw, same.backgroundRaw, same.background, same.logarithm⟩

end Recut

private theorem readsAtMarks_of_recut {K : PacketCore Tag F (n + q) (Fin.append b u)}
    {V : ServedChart S.context} {N : Set (Space (n + q))} {A : Set (Space k)} {inside : Inside K N A}
    (reads : ReadsAtMarks V.carrier V.mark (recut K N A inside)) : ReadsAtMarks V.carrier V.mark K := by
  intro W ι tests angular carried seed
  obtain ⟨far, common, germs⟩ := reads tests angular carried seed
  exact ⟨far, common, fun i sign j z here ready => SameGerms.of_recut (germs i sign j z here ready)⟩

/-- The equations are read at the marks when a list which carries them is: its members there are recuts of the
equations. Source: `04-calculus.tex:223–241,663–673,943–1016`. -/
theorem equationsRead_of_carries {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)} {V : ServedChart S.context}
    (carries : CarriesEquations P raw) (reads : ∀ e, ReadsAtMarks V.carrier V.mark (raw e).core) :
    ∀ c, ReadsAtMarks V.carrier V.mark (P.equation c) := by
  intro c
  obtain ⟨e, inside, same⟩ := carries c
  have h : ReadsAtMarks V.carrier V.mark (raw e).core := reads e
  rw [same] at h
  intro W ι
  exact readsAtMarks_of_recut (V := V) h (W := W) (ι := ι)

/-- A listed recut of the context gives the context's readings at the same old marks.
Source: `04-calculus.tex:223–241,663–673,943–1016`. -/
theorem contextRead_of_carries {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    {V : ServedChart S.context} (carries : CarriesContext S raw)
    (reads : ∀ e, ReadsAtMarks V.carrier V.mark (raw e).core) : ReadsAtMarks V.carrier V.mark S.context := by
  obtain ⟨e, inside, same⟩ := carries
  have h : ReadsAtMarks V.carrier V.mark (raw e).core := reads e
  rw [same] at h
  intro W ι
  exact readsAtMarks_of_recut (V := V) h (W := W) (ι := ι)

/-- **The solved list of an old list with the law of a finite list over the old chart.** The answers of the old list
and the readings of the context and of the members at the marks come from its law, those of the equations from the
members which carry them; the service of the solved chart (where the lead enters), one ceiling, the estimates and the
columns of the answers, the readings of the graph and the owning symbols read at the old marks
stay premises.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,210–241,663–694,795–1105`. -/
theorem solvedList_ofLaw [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    (frame : ∀ e, FrameOf S.context (raw e).core) {V : ServedChart S.context} {near₀ : Set (ComplexSpace (n + q))}
    {order₀ : ℕ} (law : FiniteListLaw V near₀ order₀ fun e => (frame e).atom) (carries : CarriesEquations P raw)
    (clean : Fin v → Bool)
    (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (inside : ∀ e, ∀ y ∈ H.graph.realDomain, realOrdinaryGraphInput y (H.branch.value y) ∈ (raw e).core.realDomain)
    (tag : H.graph.Lift) (direction : Fin (n + k))
    (V' : ServedChart (memberSlot H frame clean positive inside 0)) (branch : Space (n + k) → Space q)
    {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : (fun j => (b j : ℂ)) ∈ near)
    (estimates : ∀ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
      (A₀ : ListAnswers V (fun e => (frame e).atom) g), ∃ (g' : Fin v → PacketRequest m n k b → ℝ)
        (kept : KeptItems m v), SolvedEstimates (frameCut := PacketRestriction.refl S.context) A₀ (graphMembers H frame clean positive inside tag direction) V' branch
          near g' kept)
    (columns : ∀ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
      (A₀ : ListAnswers V (fun e => (frame e).atom) g), SolvedColumns (frameCut := PacketRestriction.refl S.context) A₀ V' branch)
    (service : RoomService V' near) (one : OneCeilingRooms V' near) (order : ℕ)
    (solved : SolvedReadsAtMarks H.graph V V') (symbols : FunctionsReadAtMarks V.carrier V.mark (symbolRaws S)) :
    Nonempty (SolvedList H.graph raw) := by
  obtain ⟨g, -, ⟨A₀⟩⟩ := law.answered
  obtain ⟨g', kept, est⟩ := estimates g A₀
  exact solvedList_ofGraph H frame clean positive inside tag direction A₀ V' branch opened contains est (columns g A₀)
    service one order solved law.reads.1 (equationsRead_of_carries carries law.reads.2) law.reads.2 symbols

/-- The members of a list with the law of a finite list over the old chart have the frame of the context. -/
theorem frameOfListed {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)} {V : ServedChart S.context}
    {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ} (listed : ListedOn V near₀ order₀ fun e => (raw e).core)
    (e : Fin v) : FrameOf S.context (raw e).core := by
  obtain ⟨t, Y, index, same, -, -⟩ := listed
  have h : (Y (index e)).core = (raw e).core := same e
  rw [← h]
  exact FrameOf.ofAtom _

/-- The members of a list with the law of a finite list over the old chart have the law of the finite list of them. -/
theorem lawOfListed {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)} {V : ServedChart S.context}
    {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ} (listed : ListedOn V near₀ order₀ fun e => (raw e).core) :
    FiniteListLaw V near₀ order₀ fun e => (frameOfListed listed e).atom := by
  have key (frame : ∀ e, FrameOf S.context (raw e).core) : FiniteListLaw V near₀ order₀ fun e => (frame e).atom := by
    obtain ⟨t, Y, index, same, -, law⟩ := listed
    have atoms : (fun e => (frame e).atom) = fun e => Y (index e) :=
      funext fun e => FrameAtom.eq_of_core (same e).symm
    rw [atoms]
    exact law.select index
  exact key (frameOfListed listed)

/-- **The solved list of a listed old list.** An old list whose members are listed over the old chart, with the law of
a finite list, has a solved list over the room of the graph; the service of the solved chart (where the lead enters),
one ceiling, the estimates and the columns of the answers, the readings of the graph and the owning symbols read at the old
marks stay premises; the list carries the equations.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,210–241,663–694,795–1105`. -/
theorem solvedList_ofListed [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    {V : ServedChart S.context} {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ}
    (listed : ListedOn V near₀ order₀ fun e => (raw e).core) (carries : CarriesEquations P raw) (clean : Fin v → Bool)
    (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (inside : ∀ e, ∀ y ∈ H.graph.realDomain, realOrdinaryGraphInput y (H.branch.value y) ∈ (raw e).core.realDomain)
    (tag : H.graph.Lift) (direction : Fin (n + k))
    (V' : ServedChart (memberSlot H (frameOfListed listed) clean positive inside 0)) (branch : Space (n + k) → Space q)
    {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : (fun j => (b j : ℂ)) ∈ near)
    (estimates : ∀ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
      (A₀ : ListAnswers V (fun e => ((frameOfListed listed) e).atom) g), ∃ (g' : Fin v → PacketRequest m n k b → ℝ)
        (kept : KeptItems m v), SolvedEstimates (frameCut := PacketRestriction.refl S.context) A₀ (graphMembers H (frameOfListed listed) clean positive inside tag direction) V'
          branch near g' kept)
    (columns : ∀ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
      (A₀ : ListAnswers V (fun e => ((frameOfListed listed) e).atom) g), SolvedColumns (frameCut := PacketRestriction.refl S.context) A₀ V' branch)
    (service : RoomService V' near) (one : OneCeilingRooms V' near) (order : ℕ)
    (solved : SolvedReadsAtMarks H.graph V V') (symbols : FunctionsReadAtMarks V.carrier V.mark (symbolRaws S)) :
    Nonempty (SolvedList H.graph raw) :=
  solvedList_ofLaw H (frameOfListed listed) (lawOfListed listed) carries clean positive inside tag direction V' branch opened contains estimates
    columns service one order solved symbols

#print axioms FrameAtom.eq_of_core
#print axioms labelCore_slotOfFrame
#print axioms labelAtlas_backgroundLabels
#print axioms SameGerms.of_recut
#print axioms equationsRead_of_carries
#print axioms contextRead_of_carries
#print axioms memberSlot_slot
#print axioms memberSlot_backgrounds
#print axioms graphMembers
#print axioms solvedList_ofGraph
#print axioms solvedList_ofLaw
#print axioms frameOfListed
#print axioms lawOfListed
#print axioms solvedList_ofListed

end Hilbert16.CleanRoom.Series
