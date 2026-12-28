import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # An open original domain for an interior reciprocal-clock cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedInteriorCutExpression (A : ℝ) : CallFreeTerminalExpression a :=
  .add (.mul (.constant A) (.inv (mixedLengthExpression C)))
    (.mul (.constant A) (.inv (mixedSecondClockExpression C)))

theorem mixedInteriorCutExpression_eval (A : ℝ) (x : Space a) :
    (mixedInteriorCutExpression C A).eval x =
      mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1 := by
  simp only [mixedInteriorCutExpression,TerminalExpression.eval,mixedLengthExpression_eval,
    mixedSecondClockExpression_eval,mixedReciprocalCut,div_eq_mul_inv]

theorem mixedInteriorCutExpression_regular (A : ℝ) {x : Space a} (hx : x ∈ K.domain) :
    (mixedInteriorCutExpression C A).RegularAt x := by
  have had := (C.admitted x).mp hx
  refine ⟨⟨trivial,terminalLinearExpression_regular _ _,?_⟩,
    ⟨trivial,terminalLinearExpression_regular _ _,?_⟩⟩
  · rw [mixedLengthExpression_eval]
    exact had.1.ne'
  · rw [mixedSecondClockExpression_eval]
    exact had.2.1.ne'

def mixedInteriorCutDomain (A : ℝ) : Set (Space a) :=
  K.domain ∩ {x | mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1 < 1/2}

/-- The interval cut restriction is open on the ORIGINAL admitted
argument domain. Its proof uses a finite rational expression in the
positive clocks, with no moving-time solution continuity assumption.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem mixedInteriorCutDomain_open (A : ℝ) : IsOpen (mixedInteriorCutDomain C A) := by
  have hcont : ContinuousOn (mixedInteriorCutExpression C A).eval K.domain :=
    fun x hx => (TerminalExpression.analyticAt_eval _
      (mixedInteriorCutExpression_regular C A hx)).continuousAt.continuousWithinAt
  have heq : (mixedInteriorCutExpression C A).eval =
      (fun x => mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) :=
    funext (mixedInteriorCutExpression_eval C A)
  change IsOpen (K.domain ∩ (fun x => mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) ⁻¹' Iio (1/2))
  rw [← heq]
  exact hcont.isOpen_inter_preimage K.domain_open isOpen_Iio

end Hilbert16.RawPackets
