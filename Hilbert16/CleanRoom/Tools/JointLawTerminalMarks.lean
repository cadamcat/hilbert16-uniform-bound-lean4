import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningIndex
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.CleanRoom.AnalyticProduct
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Tools.JointLawEvaluationAtSample
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
import Hilbert16.CleanRoom.FormalChildren
/-! # Terminal raw functions of polynomial and analytic packets

The terminal raw functions of a polynomial and of an analytic function of packets are ordinary coefficients. They
have a representative with the same domain and values at every mark. Source: `04-calculus.tex:90–109,185–241,245–313`. -/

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

end Hilbert16.CleanRoom.JointGrowth
