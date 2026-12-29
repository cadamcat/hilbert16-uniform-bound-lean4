import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.History
/-! # The global formulas of the selected stage paths -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Changing the actual background preserves the source's global
free rules when the original paid backstep is still in the path.
Source: `02-flags.tex:289–364,389–392`; `03-separation.tex:106–112`. -/
theorem ExplicitFlagPaths.globalRule_of_matching_freeData {S : FlagSequence F} {back : ℝ}
    (X : ExplicitFlagPaths S back)
    (q : ℕ) (Q : FreePath F) (l : Fin k)
    (global : GlobalFreeNodeRule S (X.subsequence q) (X.path q) back (X.tuning q) l)
    (free : Q.freeLog = (X.path q).freeLog) (anchor : Q.anchor = (X.path q).anchor)
    (mark : Q.uncappedAnchor = (X.path q).uncappedAnchor) (past : Q.start < Q.anchor - back) :
    GlobalFreeNodeRule S (X.subsequence q) Q back (X.tuning q) l := by
  have scale (c : Fin k) : Q.scale (F.freeNode c) (Q.anchor - back) =
      (X.path q).scale (F.freeNode c) ((X.path q).anchor - back) := by
    unfold FreePath.scale
    rw [Q.free_agreement c _ past, (X.path q).free_agreement c _ (X.backstep q), free, anchor]
  have alignedScale (c : Fin k) : Q.scale (F.freeNode c) ((X.path q).anchor - back) =
      (X.path q).scale (F.freeNode c) ((X.path q).anchor - back) := by
    simpa only [anchor] using scale c
  simpa only [GlobalFreeNodeRule, free, mark, anchor, alignedScale] using global

end Hilbert16.CleanRoom
