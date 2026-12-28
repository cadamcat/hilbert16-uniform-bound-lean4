import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Retained polynomial constructions of terminal residual fields

The same polynomial operation supplies the output core, packet data, local
central identity and formal arrays. Map-backed and frame-backed operations
remain distinct, since the latter do not supply a map from the context.
-/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A polynomial operation with its original output core and packet data.
Both alternatives keep the independent central formula and both sign arrays.
Source: `04-calculus.tex:245–313,1089–1118`; `11-counting.tex:872–894`. -/
inductive PolynomialRealization {s : ℕ} {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) :
    (Q : PacketCore Tag F n b) → PacketData Q → Type 1 where
  | mapped (P : PolynomialPacket A p) : PolynomialRealization A p P.core P.data
  | framed (P : FramePolynomialPacket A p) : PolynomialRealization A p P.core P.data

namespace PolynomialRealization

variable {s : ℕ} {C Q : PacketCore Tag F n b} {D : PacketData Q}
  {A : PacketTuple C s} {p : PacketPolynomial s}

/-- The exact independent-coordinate central identity of the selected operation. -/
def actual (P : PolynomialRealization A p Q D) : PacketCentralOperation A Q p.eval :=
  match P with
  | .mapped op => op.actual
  | .framed op => op.actual

/-- Both extracted sign arrays are the finite polynomial of the selected inputs. -/
def formal (P : PolynomialRealization A p Q D) :
    ∀ sign, (Q.tree.array sign).toHahnSeries =
      p.series (fun j => (A.core j).tree.array sign) :=
  match P with
  | .mapped op => op.formal
  | .framed op => op.formal

/-- Both operations preserve the original independent free-input domain. -/
def free_domain (P : PolynomialRealization A p Q D) : Q.freeDomain = C.freeDomain :=
  match P with
  | .mapped op => op.free_domain
  | .framed op => op.free_domain

/-- Retain a map precisely when the chosen operation supplied one. -/
def evaluationMap? (P : PolynomialRealization A p Q D) :
    Option (PreparedPacketEvaluationMap C Q) :=
  match P with
  | .mapped op => some op.evaluationMap
  | .framed _ => none

end PolynomialRealization

/-- The finite polynomial recipe belongs to this stored real field and these
stored operands, including their packet data. This certificate records a
construction rather than merely equality of real values.
Source: `04-calculus.tex:245–313,1089–1118`; `11-counting.tex:872–894`. -/
structure RealPolynomialRecipe (C : RealPacketField Tag F n b) {s : ℕ}
    (Y : Fin s → RealPacketField Tag F n b) (p : PacketPolynomial s)
    (Q : RealPacketField Tag F n b) where
  tuple : PacketTuple C.core s
  input_core : ∀ j, tuple.core j = (Y j).core
  input_data : ∀ j, HEq (tuple.data j) (Y j).data
  realization : PolynomialRealization tuple p Q.core Q.data

end Hilbert16.TerminalModels.TerminalRecipe
