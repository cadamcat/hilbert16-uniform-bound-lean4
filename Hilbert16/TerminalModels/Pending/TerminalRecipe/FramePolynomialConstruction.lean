import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.RealPolynomialField
/-! # Real fields of retained frame polynomial operations -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    {coordinates : RealFlagCoordinates F n b} {context : RealPacketField Tag F n b}

/-- Use the original frame operation's core and data for its real field.
Source: 04-calculus.tex:245–354; 11-counting.tex:838–879. -/
def framePolynomialRealField (leaf : Fin s → FrameLiteralLeaf coordinates context)
    (p : PacketPolynomial s) (hp : polynomialIsReal p)
    (poly : FramePolynomialPacket (frameLiteralTuple leaf) p) :
    RealPacketField Tag F n b :=
  (PolynomialRealization.framed poly).realField (fun i => (leaf i).field)
    (fun _ => rfl) (by
      intro v
      rw [polynomialRealEval_spec p hp v]
      exact Complex.ofReal_im _)

/-- The same supplied frame operation certifies the stored real field and
the original operands, including their packet data.
Source: 04-calculus.tex:245–354; 11-counting.tex:838–879. -/
def framePolynomialRealRecipe (leaf : Fin s → FrameLiteralLeaf coordinates context)
    (p : PacketPolynomial s) (hp : polynomialIsReal p)
    (poly : FramePolynomialPacket (frameLiteralTuple leaf) p) :
    RealPolynomialRecipe context (fun i => (leaf i).field) p
      (framePolynomialRealField leaf p hp poly) :=
  (PolynomialRealization.framed poly).recipe (fun i => (leaf i).field)
    (fun _ => rfl) (fun _ => HEq.rfl) (by
      intro v
      rw [polynomialRealEval_spec p hp v]
      exact Complex.ofReal_im _)

end Hilbert16.TerminalModels.TerminalRecipe
