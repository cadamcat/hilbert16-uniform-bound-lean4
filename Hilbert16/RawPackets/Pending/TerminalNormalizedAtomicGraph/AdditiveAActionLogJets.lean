import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogDerivativeIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogPartials
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
/-! # Finite old independent jets on the actual action logarithm graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionLogCallPartials {calls : ℕ} (P : Fin calls → PrimitiveCall (a + 3))
    (A : ℝ) (i : Fin a) (j : Fin 3) : TerminalExpression P :=
  liftCallFreeTerminal P (Function.Embedding.refl _) (additiveAActionLogPartialExpressions C A i j)

theorem additiveAActionLogCallPartials_regular {calls : ℕ} (P : Fin calls → PrimitiveCall (a + 3))
    (A : ℝ) (i : Fin a) (j : Fin 3) (z : Space (a + 3)) (hz : z ∈ additiveAActionLogAmbient C A) :
    (additiveAActionLogCallPartials C P A i j).RegularAt z :=
  (liftCallFreeTerminal_regular _ _ _ _).mpr (additiveAActionLogPartialExpressions_regular C A i z hz j)

theorem additiveAActionLogCallPartials_derivative {calls : ℕ} (P : Fin calls → PrimitiveCall (a + 3))
    (A : ℝ) (hA : 1 < A) (i : Fin a) (j : Fin 3)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAActionLogCallPartials C P A i j).eval (terminalBranchLift (additiveAActionLogBranch C A) x) =
      fderiv ℝ (additiveAActionLogBranch C A) x (Pi.single i 1) j := by
  rw [additiveAActionLogCallPartials, liftCallFreeTerminal_eval]
  exact congrFun (additiveAActionLogPartialExpressions_derivative C A hA i hx) j

def additiveAActionLogTerminalJet {calls : ℕ} (P : Fin calls → PrimitiveCall (a + 3))
    (A : ℝ) (word : List (Fin a)) (e : TerminalExpression P) : TerminalExpression P :=
  terminalBranchJet (additiveAActionLogCallPartials C P A) word e

theorem additiveAActionLogTerminalJet_regular {calls : ℕ} (P : Fin calls → PrimitiveCall (a + 3))
    (A : ℝ) (word : List (Fin a)) (e : TerminalExpression P) (z : Space (a + 3))
    (hz : z ∈ additiveAActionLogAmbient C A) (he : e.RegularAt z) :
    (additiveAActionLogTerminalJet C P A word e).RegularAt z :=
  terminalBranchJet_regular _ word e z (fun i j => additiveAActionLogCallPartials_regular C P A i j z hz) he

/-- The actual logarithmic action graph supplies a finite terminal
expression for every requested old independent derivative of an expression
on that graph. All chain terms and nonzero action divisors are retained.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveAActionLogTerminalJet_eval {calls : ℕ} (P : Fin calls → PrimitiveCall (a + 3))
    (A : ℝ) (hA : 1 < A) (word : List (Fin a)) (e : TerminalExpression P)
    (he : ∀ x ∈ additiveAMiddleCutDomain C A, e.RegularAt (terminalBranchLift (additiveAActionLogBranch C A) x)) :
    ∀ x ∈ additiveAMiddleCutDomain C A,
      (additiveAActionLogTerminalJet C P A word e).eval (terminalBranchLift (additiveAActionLogBranch C A) x) =
        independentJet word (fun y => e.eval (terminalBranchLift (additiveAActionLogBranch C A) y)) x := by
  apply terminalBranchJet_eval _ _ word e _ (additiveAMiddleCutDomain_open C A)
    (additiveAActionLogBranch_analytic C A hA) ?_ ?_ he
  · intro x hx i j
    exact additiveAActionLogCallPartials_regular C P A i j _ ((additiveAActionLogGraph C A hA).tied x hx).1
  · exact fun x hx i j => additiveAActionLogCallPartials_derivative C P A hA i j hx

def additiveAActionLogBranchJet (A : ℝ) (word : List (Fin a)) (j : Fin 3) :
    CallFreeTerminalExpression (a + 3) :=
  additiveAActionLogTerminalJet C Fin.elim0 A word (.coordinate (j.natAdd a))

theorem additiveAActionLogBranchJet_regular (A : ℝ) (word : List (Fin a)) (j : Fin 3)
    (z : Space (a + 3)) (hz : z ∈ additiveAActionLogAmbient C A) :
    (additiveAActionLogBranchJet C A word j).RegularAt z :=
  additiveAActionLogTerminalJet_regular C Fin.elim0 A word _ z hz trivial

theorem additiveAActionLogBranchJet_eval (A : ℝ) (hA : 1 < A) (word : List (Fin a)) (j : Fin 3)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAActionLogBranchJet C A word j).eval (terminalBranchLift (additiveAActionLogBranch C A) x) =
      independentJet word (fun y => additiveAActionLogBranch C A y j) x := by
  have h := additiveAActionLogTerminalJet_eval C Fin.elim0 A hA word (.coordinate (j.natAdd a))
    (fun _ _ => trivial) x hx
  simpa only [additiveAActionLogBranchJet, TerminalExpression.eval, terminalBranchLift, Fin.append_right] using h

end Hilbert16.RawPackets
