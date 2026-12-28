import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
/-!
# Common corner data for the bounded terminal generator-jet compiler.

The bounded terminal corner supplies, for every used old primitive call, an
exact kernel rewriting whose finitely many new primitive calls live over a
per-kernel enlarged space. This file fixes the shared index types, the
combined call family on one common enlarged space, and the iterated symbolic
derivatives used to express old generator jets. No proofs are done here
beyond elementary embedding bookkeeping.
-/

noncomputable section

namespace Hilbert16.GeneratorJets

open Hilbert16.Blueprint

variable {a n m extra : ℕ} {S : Blueprint.OpenSystem a n m}
  (E : Blueprint.TerminalSystem S) (G : S.Generated extra)
  {sequence : ℕ → Blueprint.Space (a + n + extra)}
  (C : Blueprint.BoundedTerminalJetCorner E G sequence)

/-- Indices of old primitive calls actually used by the terminal system. -/
abbrev UsedOld : Type :=
  { j : Fin E.callCount // j ∈ E.usedCalls }

instance UsedOld.fintype : Fintype (UsedOld E) :=
  Subtype.fintype _

/-- The rewriting supplied by the corner for one used old call. -/
abbrev cornerRewriting (j : UsedOld E) :
    Blueprint.KernelJetRewriting (E.call j.1).primitive.kernel
      (Blueprint.wordsThrough (E.call j.1).argumentCount
        (E.primitiveOrder + G.demandOrder)) :=
  C.rewriting j.1 j.2

/-- Flattened branch coordinates of all corner rewriting graphs. -/
abbrev BranchCoords : Type :=
  Σ _j : UsedOld E, Fin (cornerRewriting E G C _j).extra

instance BranchCoords.fintype : Fintype (BranchCoords E G C) := by
  unfold BranchCoords
  infer_instance

/-- Number of adjoined rewriting-branch coordinates. -/
abbrev branchAdded : ℕ :=
  Fintype.card (BranchCoords E G C)

/-- Common enlarged dimension: the old tuple plus all rewriting branches. -/
abbrev midDim : ℕ :=
  (a + n + extra) + branchAdded E G C

/-- Position of one rewriting-branch coordinate in the adjoined block. -/
def branchPos : BranchCoords E G C ↪ Fin (branchAdded E G C) :=
  (Fintype.equivFin (BranchCoords E G C)).toEmbedding

/-- One rewriting-branch block core: positions inside the adjoined block. -/
def branchCore (j : UsedOld E) :
    Fin (cornerRewriting E G C j).extra ↪ Fin (branchAdded E G C) :=
  ⟨fun l => branchPos E G C ⟨j, l⟩, fun l₁ l₂ h => by
    have hsig := (branchPos E G C).injective h
    cases hsig
    rfl⟩

/-- Old-argument block embedding into the common enlarged space. -/
def embOld : Fin (a + n) ↪ Fin (midDim E G C) :=
  (Fin.castAddEmb extra).trans (Fin.castAddEmb (branchAdded E G C))

/-- One rewriting-branch block embedding into the common enlarged space. -/
def embBranch (j : UsedOld E) :
    Fin (cornerRewriting E G C j).extra ↪ Fin (midDim E G C) :=
  (branchCore E G C j).trans (Fin.natAddEmb (a + n + extra))

/-- Old-argument half of one rewriting space, into the old block. -/
def embCornerLeft (j : UsedOld E) :
    Fin (E.call j.1).argumentCount ↪ Fin (a + n + extra) :=
  (E.call j.1).slot.trans (Fin.castAddEmb extra)

/-- Both blocks together: embedding of one rewriting space into the common one. -/
def embCorner (j : UsedOld E) :
    Fin ((E.call j.1).argumentCount + (cornerRewriting E G C j).extra) ↪
      Fin (midDim E G C) :=
  Function.Embedding.trans
    (Function.Embedding.trans finSumFinEquiv.symm.toEmbedding
      ((embCornerLeft E j).sumMap (branchCore E G C j)))
    finSumFinEquiv.toEmbedding

/-- Index type of the combined call family. -/
abbrev CombinedIdx : Type :=
  Σ _j : UsedOld E, Fin (cornerRewriting E G C _j).callCount

instance CombinedIdx.fintype : Fintype (CombinedIdx E G C) := by
  unfold CombinedIdx
  infer_instance

/-- The combined call family on the common enlarged space. -/
def combinedCalls :
    (Σ _j : UsedOld E, Fin (cornerRewriting E G C _j).callCount) →
      Blueprint.PrimitiveCall (midDim E G C) :=
  fun c => ⟨_, (cornerRewriting E G C c.1).call c.2 |>.primitive,
    ((cornerRewriting E G C c.1).call c.2 |>.slot).trans (embCorner E G C c.1)⟩

/-- Fin-indexed combined call family. -/
def combinedCallsFin : Fin (Fintype.card (CombinedIdx E G C)) →
    Blueprint.PrimitiveCall (midDim E G C) :=
  fun k => combinedCalls E G C ((Fintype.equivFin (CombinedIdx E G C)).symm k)

/-- Combined index of a corner call. -/
def combinedIdx (j : UsedOld E) (k : Fin (cornerRewriting E G C j).callCount) :
    Fin (Fintype.card (CombinedIdx E G C)) :=
  (Fintype.equivFin (CombinedIdx E G C)) ⟨j, k⟩

/-- The combined family reindexed into a larger adjoined block. -/
def reindexedCalls (rd : ℕ) : CombinedIdx E G C → Blueprint.PrimitiveCall (midDim E G C + rd) :=
  fun c => ⟨_, (combinedCalls E G C c).primitive,
    (combinedCalls E G C c).slot.trans (Fin.castAddEmb rd)⟩

/-- Old independent arguments of one used call at an enlarged point. -/
def oldArgs (j : UsedOld E) (x : Blueprint.Space (a + n + extra)) :
    Blueprint.Space (E.call j.1).argumentCount :=
  (E.call j.1).arguments (S.original extra x)

/-- The tuple of all rewriting branches at an enlarged point. -/
def branchTuple (x : Blueprint.Space (a + n + extra)) :
    Blueprint.Space (branchAdded E G C) :=
  fun b =>
    let c := (Fintype.equivFin (BranchCoords E G C)).symm b
    (cornerRewriting E G C c.1).graph.branch (oldArgs E c.1 x) c.2

/-- Iterated symbolic partial derivatives along a coordinate word. -/
def partialFold {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D}
    (e : Blueprint.TerminalExpression P) (w : List (Fin D)) :
    Blueprint.TerminalExpression P :=
  w.foldr (fun i acc => Hilbert16.MatchingSystems.TerminalExpression.partialDeriv i acc) e

end Hilbert16.GeneratorJets
