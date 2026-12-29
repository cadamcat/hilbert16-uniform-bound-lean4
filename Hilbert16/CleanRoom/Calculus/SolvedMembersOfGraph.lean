import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.Calculus.SolvedMemberReads
import Hilbert16.CleanRoom.Calculus.SolvedMemberLaws
import Hilbert16.CleanRoom.Calculus.SeriesLabelGerms
/-! # The solved members over the room of the graph

Old scalars with the frame of the context are scalars over its frame; only the first of a list need restrict the
context. Their solved slots over the room of the graph, with the paths of the marks of the graph, are pulled slots:
the backgrounds and the logarithms of every slot are those of the context pulled back along the sheets. They are solved
members with the frame of the first slot. Over this room the members' paths are those of the graph, their room is the
room of the graph, the first member lies in the frame, and the slots, their calculated arrays and backgrounds are those
of the solved slots. So these members give their solved list from the remaining inputs of the solve, and a list with
the law of a finite list over the old chart gives its answers and its readings at the marks.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:90–158,210–241,663–694,905–1105`. -/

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

end Members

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

end Hilbert16.CleanRoom.Series
