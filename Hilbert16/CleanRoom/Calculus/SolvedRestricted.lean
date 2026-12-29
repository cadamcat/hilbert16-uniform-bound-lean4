import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.SolvedCutRoom
import Hilbert16.CleanRoom.Calculus.SymbolRawsAtMarks
/-! # The solved list of an old list over a restricted frame

An old list may be listed over the served chart of the context restricted to the frame of its first member, whose room
may be smaller than that of the context. Its members are solved on the room of the graph cut to that frame: there the
graph inputs lie in the room of every member, the targets and regimes of the context enter it, and the backgrounds,
logarithms and real lift of the members are those of the context through the restriction. So the solve of the members
over a frame which restricts the context gives the solved list on the cut room, from the same kind of inputs as over the
context: a served chart of the first slot with its service in one neighbourhood and its rooms below one ceiling, the
estimates and columns of the old answers, and the readings of the graph at the marks.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,210–241,623–694,795–1105`. -/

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

end Hilbert16.CleanRoom.Series
