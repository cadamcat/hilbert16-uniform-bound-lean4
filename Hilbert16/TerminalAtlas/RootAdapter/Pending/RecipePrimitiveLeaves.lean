import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The primitive occurrences of a finite recipe

An address follows the operands of the displayed polynomial syntax.
It selects the exact old packet and its occurrence, with the original
coefficient table and chart packet. These addresses index the primitive
replays on a common refined chart.
Source: `04-calculus.tex:95–109,245–354,1107–1137`. -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Joint

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- One address for a primitive occurrence, with repeated operands
getting their own address. -/
def PrimitiveLeaves : RootExpression C → Type
  | .primitive .. => Unit
  | .polynomial _ fs => Σ i, PrimitiveLeaves (fs i)
  | _ => Empty

instance (f : RootExpression C) : Finite (PrimitiveLeaves f) := by
  induction f with
  | primitive => exact inferInstanceAs (Finite Unit)
  | coordinate => exact inferInstanceAs (Finite Empty)
  | analytic => exact inferInstanceAs (Finite Empty)
  | monomial => exact inferInstanceAs (Finite Empty)
  | polynomial p fs ih =>
    letI : ∀ i, Finite (PrimitiveLeaves (fs i)) := ih
    exact inferInstanceAs (Finite (Σ i, PrimitiveLeaves (fs i)))

/-- The selected old data at a primitive address. -/
structure PrimitiveLeaf (Tag : Type) (C : RealFlagCoordinates F n b) where
  arity : ℕ
  kernel : ScalarKernel arity
  model : PrimitiveCertificate kernel
  input : PrimitiveFlagMap model C
  word : List (Fin arity)
  core : PacketCore Tag F n b
  occurrence : PrimitiveOccurrence model input word

/-- Follow the exact operand packets and occurrence tree of the recipe. -/
def primitiveLeaf : (f : RootExpression C) → PacketCore Tag F n b →
    Occurrences Tag f → PrimitiveLeaves f → PrimitiveLeaf Tag C
  | .primitive model input word, Q, w, _ => ⟨_, _, model, input, word, Q, w⟩
  | .polynomial _ fs, _, w, ⟨i, leaf⟩ => primitiveLeaf (fs i) (w.1 i) (w.2 i) leaf
  | .coordinate _, _, _, leaf => Empty.elim leaf
  | .analytic .., _, _, leaf => Empty.elim leaf
  | .monomial _, _, _, leaf => Empty.elim leaf

/-- A primitive address inherits its realization, and its packet uses
the main frame's logarithms and background atlas on the main room. -/
theorem primitiveLeaf_reads (f : RootExpression C) (Q : PacketCore Tag F n b)
    (w : Occurrences Tag f) (realizes : RealizesAt f w Q) (leaf : PrimitiveLeaves f) :
    let L := primitiveLeaf f Q w leaf
    L.occurrence.Realizes L.core ∧ Q.realDomain ⊆ L.core.realDomain ∧
      L.core.logarithm = Q.logarithm ∧ L.core.backgroundAtlas = Q.backgroundAtlas := by
  induction f generalizing Q with
  | primitive => exact ⟨realizes, subset_rfl, rfl, rfl⟩
  | coordinate => exact Empty.elim leaf
  | analytic => exact Empty.elim leaf
  | monomial => exact Empty.elim leaf
  | polynomial p fs ih =>
    obtain ⟨i, h⟩ : Σ i, PrimitiveLeaves (fs i) := leaf
    have read := realizes.1.2.2.2.2 i
    obtain ⟨actual, room, log, atlas⟩ := ih i (w.1 i) (w.2 i) (realizes.2 i).1 h
    exact ⟨actual, (realizes.1.1 i).trans room, log.trans read.1, atlas.trans read.2.1⟩

#print axioms primitiveLeaf_reads

end Hilbert16.CleanRoom.Joint
