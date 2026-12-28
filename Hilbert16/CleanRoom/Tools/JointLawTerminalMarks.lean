import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorTree
import Hilbert16.AnalyticOperations.SourceDomains.Pending.Validity
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticRepresentatives
import Hilbert16.CleanRoom.AnalyticTerminal
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.InputSelection
import Hilbert16.CleanRoom.TargetProduct
import Hilbert16.CleanRoom.Tools.JointLawEvaluationAtSample
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Atom
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.Retest.FormalArray
/-! # Terminal raw functions of polynomial and analytic packets

The terminal raw functions of a polynomial and of an analytic function of packets are ordinary coefficients. They
have a representative with the same domain and values at every mark. Source: `04-calculus.tex:90–109,185–241,245–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.CleanRoom.Calculation Hilbert16.AnalyticOperations Set

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

private theorem ordinary_marks {g : LiftedFunction Tag (n + k)} {c : ComplexOrdinaryGerm b}
    {A : OrdinaryCoefficient n b c} (eq : g = ordinaryLifted Tag k A) (r : g.Representative) (t : Tag) :
    ∃ r' : g.Representative, g.tag r' = t ∧ g.domain r' = g.domain r ∧ g.value r' = g.value r := by
  subst eq
  exact ⟨t, rfl, rfl, rfl⟩

theorem framePoly_terminalMarksFree (X : PacketTuple C s) (p : PacketPolynomial s) :
    TerminalMarksFree (framePolyAtom X p).core.toPacketAtlas :=
  fun sign ν => ordinary_marks (polyOrdinaryTerminalRaw_leaf X p sign ν)

#print axioms framePoly_terminalMarksFree
end Hilbert16.CleanRoom.JointGrowth
