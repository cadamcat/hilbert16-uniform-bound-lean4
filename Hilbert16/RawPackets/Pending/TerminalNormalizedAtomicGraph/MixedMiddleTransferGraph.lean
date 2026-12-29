import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleCallControls
/-! # The same middle source transfer as a regular scalar state -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))} {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

def mixedMiddleTransferGraph (swapped : Bool) (R : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalExpressionGraphExtension (mixedMiddleCallGraph C V swapped R hzero)
    (fun _ : Fin 1 => mixedMiddleCallValue C V R)
    (fun _ hz _ => mixedMiddleCallValue_regular C V swapped R hzero hz)

def mixedMiddleTransferCalls (R : KernelJetRewriting K words) :=
  fun j => terminalExtendCall 1 (mixedMiddleCallCalls C V R j)

def mixedMiddleTransferEquations (swapped : Bool) (R : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  terminalStateEquationExpressions (mixedMiddleCallEquations C V swapped R hzero)
    (fun _ : Fin 1 => mixedMiddleCallValue C V R)

theorem mixedMiddleTransferEquations_finite (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+(((((2+a)+R.extra)+1)+((a+1)+MixedOriginalArity S))+1))}
    (hz : z ∈ (mixedMiddleTransferGraph C V swapped R hzero).ambient) :
    ∀ j, (mixedMiddleTransferEquations C V swapped R hzero j).RegularAt z ∧
      (mixedMiddleTransferEquations C V swapped R hzero j).eval z =
        (mixedMiddleTransferGraph C V swapped R hzero).equation z j :=
  terminalStateEquationExpressions_finite (mixedMiddleCallGraph C V swapped R hzero)
    (mixedMiddleCallEquations C V swapped R hzero)
    (fun _ hy => mixedMiddleCallEquations_finite C V swapped R hzero hy)
    (fun _ : Fin 1 => mixedMiddleCallValue C V R)
    (fun _ hy _ => mixedMiddleCallValue_regular C V swapped R hzero hy) z hz

theorem mixedMiddleTransferCalls_admitted (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+(((((2+a)+R.extra)+1)+((a+1)+MixedOriginalArity S))+1))}
    (hz : z ∈ (mixedMiddleTransferGraph C V swapped R hzero).ambient) :
    ∀ j, (mixedMiddleTransferCalls C V R j).arguments z ∈ (mixedMiddleTransferCalls C V R j).primitive.kernel.domain := by
  intro j
  rw [mixedMiddleTransferCalls,terminalExtendCall_arguments]
  exact mixedMiddleCallCalls_admitted C V swapped R hzero hz j

/-- The actual middle transfer is adjoined with a unit state equation.
All earlier implicit equations and the SAME source calls remain in the
finite graph. Source: 10-terminal.tex:890–945;
11-counting.tex:742–778. -/
theorem mixedMiddleTransferGraph_branch_actual (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedMiddleTransferGraph C V swapped R hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    (mixedMiddleTransferGraph C V swapped R hzero).branch x =
      Fin.append ((mixedMiddleCallGraph C V swapped R hzero).branch x)
        (fun _ : Fin 1 => V.source.room.kernel.transfer (mixedDampedMiddleArguments (S := S) C V.cut x)) := by
  rw [mixedMiddleTransferGraph,terminalExpressionGraphExtension_branch]
  apply congrArg (Fin.append ((mixedMiddleCallGraph C V swapped R hzero).branch x))
  funext j
  exact mixedMiddleCallValue_eval C V swapped R hzero hx hcut

/-- Extending by the output state preserves the complete independent
call tuples and their original regimes. Source: 10-terminal.tex:890–945;
11-counting.tex:838–871. -/
theorem mixedMiddleTransferCalls_regimes (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) (point : ℕ → Space a)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (mixedMiddleCallCalls C V R j)
      (fun n => Fin.append (point n) ((mixedMiddleCallGraph C V swapped R hzero).branch (point n))))) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (mixedMiddleTransferCalls C V R j)
      (fun n => Fin.append (point n) ((mixedMiddleTransferGraph C V swapped R hzero).branch (point n)))) := by
  intro j
  obtain ⟨room⟩ := regimes j
  refine ⟨terminalExtendedCallRegime 1 (mixedMiddleCallCalls C V R j) _ _ ?_ room⟩
  intro n
  rw [mixedMiddleTransferGraph,terminalExpressionGraphExtension_branch,terminalExtensionOldProjection_append]

end Hilbert16.RawPackets
