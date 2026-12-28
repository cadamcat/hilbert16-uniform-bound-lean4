import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
/-! # Both reciprocal clock ratios on one regular independent graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedReciprocalRatios : Fin 2 → CallFreeTerminalExpression a :=
  ![mixedAuxiliaryExpression C true,mixedAuxiliaryExpression C false]

theorem mixedReciprocalRatios_regular {x : Space a} (hx : x ∈ K.domain) :
    ∀ j, (mixedReciprocalRatios C j).RegularAt x := by
  intro j
  fin_cases j <;> exact mixedAuxiliaryExpression_regular C _ hx

def mixedReciprocalRatioGraph : RegularGraph a 2 :=
  terminalExplicitGraph K.domain K.domain_open (mixedReciprocalRatios C)
    (fun _ hx => mixedReciprocalRatios_regular C hx)

theorem mixedReciprocalRatioGraph_branch (x : Space a) :
    (mixedReciprocalRatioGraph C).branch x =
      ![(C.layout x).1/(C.layout x).2.1,(C.layout x).2.1/(C.layout x).1] := by
  ext j
  fin_cases j <;> exact mixedAuxiliaryExpression_eval C _ x

def mixedReciprocalRatioEquations (j : Fin 2) : CallFreeTerminalExpression (a+2) :=
  terminalExplicitGraphExpression Fin.elim0 (mixedReciprocalRatios C) j

theorem mixedReciprocalRatioEquations_finite {z : Space (a+2)}
    (hz : z ∈ (mixedReciprocalRatioGraph C).ambient) (j : Fin 2) :
    (mixedReciprocalRatioEquations C j).RegularAt z ∧
      (mixedReciprocalRatioEquations C j).eval z = (mixedReciprocalRatioGraph C).equation z j := by
  exact ⟨terminalExplicitGraphExpression_regular _ _ z j (mixedReciprocalRatios_regular C hz j),
    terminalExplicitGraphExpression_eval _ _ z j⟩

/-- Both ratios are actual graph coordinates. In either orientation the
previous auxiliary coordinate is retained literally, while the original
independent base remains the entire admitted domain.
Source: 08-mixed.tex:41–65; 10-terminal.tex:890–945;
11-counting.tex:724–778. -/
theorem mixedReciprocalRatioGraph_auxiliary (swapped : Bool) (x : Space a) :
    (mixedReciprocalRatioGraph C).branch x (if swapped then 0 else 1) =
      (mixedAuxiliaryGraph C swapped).branch x 0 := by
  cases swapped <;> rfl

def mixedReciprocalOldExpression (e : CallFreeTerminalExpression a) :
    CallFreeTerminalExpression (a+2) := liftCallFreeTerminal Fin.elim0 (Fin.castAddEmb 2) e

theorem mixedReciprocalOldExpression_eval (e : CallFreeTerminalExpression a) (x : Space a) :
    (mixedReciprocalOldExpression e).eval (terminalGraphLift (mixedReciprocalRatios C) x) = e.eval x := by
  rw [mixedReciprocalOldExpression,liftCallFreeTerminal_eval]
  congr 1
  ext j
  exact Fin.append_left _ _ j

theorem mixedReciprocalOldExpression_regular (e : CallFreeTerminalExpression a) (z : Space (a+2))
    (he : e.RegularAt (firstBlockCLM a 2 z)) : (mixedReciprocalOldExpression e).RegularAt z :=
  (liftCallFreeTerminal_regular _ _ _ _).mpr he

end Hilbert16.RawPackets
