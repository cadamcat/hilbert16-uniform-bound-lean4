import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInteriorTransferGraph
/-! # The actual divergent middle clock is a literal full graph coordinate -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

def mixedFullMiddleAnchorEmbedding (a : ℕ) (S : MixedSpec) (rfirst rlast : ℕ) :
    Fin ((a+1)+MixedOriginalArity S) ↪ Fin (a+MixedFullTransferExtra a S rfirst rlast) :=
  ((((terminalExtensionNewEmbedding a (((2+a)+rfirst)+1) ((a+1)+MixedOriginalArity S)).trans
    (terminalExtensionOldEmbedding a ((((2+a)+rfirst)+1)+((a+1)+MixedOriginalArity S)) 1)).trans
      (terminalExtensionOldEmbedding a (MixedMiddleTransferExtra a S rfirst) a)).trans
        (terminalExtensionOldEmbedding a (MixedLastArgumentExtra a S rfirst) rlast)).trans
          (terminalExtensionOldEmbedding a (MixedLastArgumentExtra a S rfirst+rlast) 1)

theorem mixedFullMiddleAnchorEmbedding_projection {a : ℕ} {S : MixedSpec} {rfirst rlast : ℕ}
    (z : Space (a+MixedFullTransferExtra a S rfirst rlast)) :
    (fun j => z (mixedFullMiddleAnchorEmbedding a S rfirst rlast j)) =
      terminalExtensionNewProjection a (((2+a)+rfirst)+1) ((a+1)+MixedOriginalArity S)
        (terminalExtensionOldProjection a ((((2+a)+rfirst)+1)+((a+1)+MixedOriginalArity S)) 1
          (terminalExtensionOldProjection a (MixedMiddleTransferExtra a S rfirst) a
            (terminalExtensionOldProjection a (MixedLastArgumentExtra a S rfirst) rlast
              (terminalExtensionOldProjection a (MixedLastArgumentExtra a S rfirst+rlast) 1 z)))) := by
  change (fun j => (fun k => (fun l => (fun m => (fun n => z
    (terminalExtensionOldEmbedding a (MixedLastArgumentExtra a S rfirst+rlast) 1 n))
      (terminalExtensionOldEmbedding a (MixedLastArgumentExtra a S rfirst) rlast m))
        (terminalExtensionOldEmbedding a (MixedMiddleTransferExtra a S rfirst) a l))
          (terminalExtensionOldEmbedding a ((((2+a)+rfirst)+1)+((a+1)+MixedOriginalArity S)) 1 k))
            (terminalExtensionNewEmbedding a (((2+a)+rfirst)+1) ((a+1)+MixedOriginalArity S) j)) = _
  rw [terminalExtensionOldEmbedding_projection,terminalExtensionOldEmbedding_projection,
    terminalExtensionOldEmbedding_projection,terminalExtensionOldEmbedding_projection,
    terminalExtensionNewEmbedding_projection]

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))} {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

theorem mixedFullMiddleAnchorEmbedding_actual (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).base) :
    (fun j => (Fin.append x ((mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).branch x))
      (mixedFullMiddleAnchorEmbedding a S Rfirst.extra Rlast.extra j)) =
        mixedDampedMiddleAnchor C V.cut swapped x := by
  rw [mixedFullMiddleAnchorEmbedding_projection]
  change terminalExtensionNewProjection a (((2+a)+Rfirst.extra)+1) ((a+1)+MixedOriginalArity S)
    (terminalExtensionOldProjection a ((((2+a)+Rfirst.extra)+1)+((a+1)+MixedOriginalArity S)) 1
      (terminalExtensionOldProjection a (MixedMiddleTransferExtra a S Rfirst.extra) a
        (terminalExtensionOldProjection a (MixedLastArgumentExtra a S Rfirst.extra) Rlast.extra
          (terminalExtensionOldProjection a (MixedLastArgumentExtra a S Rfirst.extra+Rlast.extra) 1
            (Fin.append x ((mixedLastTransferGraph C V swapped Rfirst Rlast hzero).branch x)))))) = _
  rw [mixedLastTransferGraph_middle,mixedMiddleTransferGraph_anchor C V swapped Rfirst hzero hx.1.1.1 hx.2.2]

/-- The retained literal middle clock diverges with the actual normalized
source clock. No coordinate extraction from a merely unbounded linear
combination is needed. Source: 10-terminal.tex:890–945;
11-counting.tex:724–778,838–871. -/
theorem mixedFullMiddleAnchor_clock (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).base) :
    (Fin.append x ((mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).branch x))
      (mixedFullMiddleAnchorEmbedding a S Rfirst.extra Rlast.extra ((0 : Fin (MixedOriginalArity S)).natAdd (a+1))) =
        mixedReciprocalMiddleLength V.cut (C.layout x).1 (C.layout x).2.1 := by
  have h := congrFun (mixedFullMiddleAnchorEmbedding_actual C V swapped Rfirst Rlast hzero hx)
    ((0 : Fin (MixedOriginalArity S)).natAdd (a+1))
  rw [h]
  simp [mixedDampedMiddleAnchor,mixedDampedMiddleArguments,mixedEquiv,mixedEquivLin]
  rfl

end Hilbert16.RawPackets
