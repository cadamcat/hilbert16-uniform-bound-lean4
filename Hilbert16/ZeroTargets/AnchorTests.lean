import Hilbert16.ZeroTargets.TargetSubseq
/-
Zero root targets: independent tests along a receding sequence.

Mathematical names only. Given targets and a sequence receding to infinity,
extract a strictly monotone subsequence whose composition stays strictly
monotone, comap the targets along it, and take independent tests there.
The test anchors then track the original targets along the composed
subsequence. Source: 03-separation.tex:222–227.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Comapped targets share the core's first band. -/
theorem comap_firstBand {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (T : PacketTargets C R) {sub : ℕ → ℕ} (hsub : StrictMono sub) :
    (targetsComap T hsub).firstBand = C.firstBand := by
  have hband : T.firstBand = C.firstBand := by
    apply Fin.ext
    rw [T.firstBand_zero, C.firstBand_zero]
  exact hband

end Hilbert16.ZeroTargets
