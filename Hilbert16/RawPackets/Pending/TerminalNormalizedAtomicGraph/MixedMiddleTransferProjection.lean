import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
/-! # Exact original states and full call tuples inside the middle state graph -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))} {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

/-- Both extensions preserve the full first-state tuple, including its
original endpoint reduction coordinates. Source: 10-terminal.tex:890–945;
11-counting.tex:742–778. -/
theorem mixedMiddleTransferGraph_first (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) (x : Space a) :
    terminalExtensionOldProjection a (((2+a)+R.extra)+1) ((a+1)+MixedOriginalArity S)
      (terminalExtensionOldProjection a ((((2+a)+R.extra)+1)+((a+1)+MixedOriginalArity S)) 1
        (Fin.append x ((mixedMiddleTransferGraph C V swapped R hzero).branch x))) =
          Fin.append x ((mixedFirstTransferGraph C V.cut R hzero).branch x) := by
  rw [mixedMiddleTransferGraph,terminalExpressionGraphExtension_branch,terminalExtensionOldProjection_append,
    mixedMiddleCallGraph,terminalSourceArgumentGraph_branch,terminalExtensionOldProjection_append]
  rfl

/-- The actual full middle tuple, including its oriented auxiliary ratio,
is recovered by one literal new-block projection after removing the
output state. Source: 08-mixed.tex:41–65; 10-terminal.tex:890–945;
11-counting.tex:724–778,838–871. -/
theorem mixedMiddleTransferGraph_anchor (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedFirstTransferGraph C V.cut R hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    terminalExtensionNewProjection a (((2+a)+R.extra)+1) ((a+1)+MixedOriginalArity S)
      (terminalExtensionOldProjection a ((((2+a)+R.extra)+1)+((a+1)+MixedOriginalArity S)) 1
        (Fin.append x ((mixedMiddleTransferGraph C V swapped R hzero).branch x))) =
          mixedDampedMiddleAnchor C V.cut swapped x := by
  rw [mixedMiddleTransferGraph,terminalExpressionGraphExtension_branch,terminalExtensionOldProjection_append,
    mixedMiddleCallGraph_branch_actual C V swapped R hzero hx hcut,terminalExtensionNewProjection_append]

/-- On every point of the open original base with an interior cut, the
middle scalar state is the actual old solution at the last cut.
Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:742–778. -/
theorem mixedMiddleTransferGraph_cut_state (swapped : Bool) (R : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedMiddleTransferGraph C V swapped R hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    lastBlockCLM ((((2+a)+R.extra)+1)+((a+1)+MixedOriginalArity S)) 1
      ((mixedMiddleTransferGraph C V swapped R hzero).branch x) 0 =
        K.solution x (1-mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) := by
  have hfirst : x ∈ (mixedFirstTransferGraph C V.cut R hzero).base := hx.1
  have hadmit : mixedDampedMiddleArguments (S := S) C V.cut x ∈ V.source.room.kernel.domain := by
    have hh := hx.2
    change V.middleCall.arguments (fun j => (mixedMiddleCallExpressions C V.cut swapped R j).eval
      (Fin.append x ((mixedFirstTransferGraph C V.cut R hzero).branch x))) ∈ V.source.room.kernel.domain at hh
    rw [mixedMiddleCallExpressions_eval,
      mixedMiddleAnchorExpressions_eval C V.cut V.cut_positive.le swapped R hzero hfirst hcut,
      V.middleCall_arguments] at hh
    exact hh
  rw [mixedMiddleTransferGraph_branch_actual C V swapped R hzero hx hcut,terminal_lastBlock_append]
  exact mixed_damped_middle_transfer_identity V x
    ((mixedFirstPullbackGraph_base C V.cut R hzero x).mp hfirst).1 hcut.le hadmit

end Hilbert16.RawPackets
