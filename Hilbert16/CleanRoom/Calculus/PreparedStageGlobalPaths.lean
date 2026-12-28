import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StagePaths
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.ConstructionPackage
import Hilbert16.FlagPaths.PathConstruction
import Hilbert16.FlagPaths.Pending.GlobalRuleAt
/-! # The global formulas of the selected stage paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The global formulas concern the actual selected stage path,
its source-sequence index and its own fixed tuning.
Source: `02-flags.tex:288–350,429–487`; `04-calculus.tex:46–57`. -/
theorem StageHistory.flagPaths_globalRules (H : StageHistory source Y B)
    (R : PacketRequest m n k b) (q : ℕ) (l : Fin k) :
    let X := H.flagPaths R
    GlobalFreeNodeRule B.flag (X.subsequence q) (X.path q) R.backstep (X.tuning q) l := by
  dsimp only [StageHistory.flagPaths]
  unfold Hilbert16.FlagPaths.explicitFlagPaths
  dsimp only
  exact Hilbert16.FlagPaths.global_rule_at _ _ _ _ _ _ _ l

/-- All fixed cap tunings are at most one on a single selected tail.
The backstep and free functions are those of the same selected path.
Source: `02-flags.tex:305–322,793–835`. -/
theorem StageHistory.flagPaths_smallTunings (H : StageHistory source Y B)
    (R : PacketRequest m n k b) :
    ∀ᶠ q : ℕ in atTop, ∀ l, (H.flagPaths R).tuning q l ≤ 1 := by
  apply eventually_all.2
  intro l
  exact ((H.flagPaths_tuning R l).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono
    (fun q h => le_of_lt h)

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

#print axioms StageHistory.flagPaths_globalRules
#print axioms StageHistory.flagPaths_smallTunings
#print axioms ExplicitFlagPaths.globalRule_of_matching_freeData

end Hilbert16.CleanRoom
