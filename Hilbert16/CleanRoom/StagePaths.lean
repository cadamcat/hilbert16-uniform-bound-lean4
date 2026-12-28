import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CapTests
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagPaths.PathConstruction
/-! # The cap bounds on the actual paths of a chart history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagPaths
open scoped Topology

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  (H : StageHistory source Y B) (R : PacketRequest m n k b)

/-- Run the free path construction at the stage's own
saturated reference sequence and the requested backstep.
Source: `02-flags.tex:288–350`, `04-calculus.tex:46–57`. -/
def flagPaths (_ : StageHistory source Y B) (R : PacketRequest m n k b) :
    ExplicitFlagPaths B.flag R.backstep :=
  explicitFlagPaths B.flag B.flag_saturated
    ((Nat.zero_le _).trans_lt (Y 0).core.firstBand.isLt) _ R.backstep_nonnegative

theorem flagPaths_at (q : ℕ) (j : Fin m) :
    let X := H.flagPaths R
    (X.path q).referenceLog j (X.path q).anchor =
      ((Y 0).core.realLogarithm (B.point (X.subsequence q)) (B.admissible (X.subsequence q)) j).value.re := by
  dsimp only
  rw [(H.flagPaths R).through_anchor,B.flag_scale,Real.log_exp]

theorem flagPaths_tuning (l : Fin k) :
    Tendsto (fun q => (H.flagPaths R).tuning q l) atTop (𝓝 0) :=
  (H.flagPaths R).tuning_zero l

/-- Both cap sums are small on the requested forward interval.
The bound is uniform over all reindexings that keep these free
logs, even when the ordinary trials or backgrounds vary.
Source: `02-flags.tex:305–322,470–487`, `04-calculus.tex:46–57`. -/
theorem flagPaths_control {ι : Type} (T : ι → PacketTest F n b R) (q : ι → ℕ)
    (same : ∀ i, (T i).path.freeLog = ((H.flagPaths R).path (q i)).freeLog)
    (anchor : ∀ i, ((H.flagPaths R).path (q i)).anchor ≤ (T i).workingAnchor) :
    ∀ a e c : Fin m, e.val = a.val + 1 → e ∈ Set.range F.freeNode →
    c ∈ Set.range F.freeNode → e < c → LeadingChild F a c →
    ∀ ε : ℝ, 0 < ε → ∃ U : ℝ, ∀ i u, U ≤ u → (T i).workingAnchor - R.backstep ≤ u →
      (T i).path.referenceLog e u - (T i).path.referenceLog c u ≤
        ε * Real.exp ((T i).path.referenceLog c u) ∧
      (T i).path.rate e u - (T i).path.rate c u ≤
        ε * Real.exp ((T i).path.referenceLog c u) * (T i).path.rate c u :=
  Cap.tests B.flag_saturated ((Nat.zero_le _).trans_lt (Y 0).core.firstBand.isLt)
    R.backstep_nonnegative T q same fun i =>
      ((H.flagPaths R).backstep _).trans_le (sub_le_sub (anchor i) le_rfl)

#print axioms flagPaths
#print axioms flagPaths_at
#print axioms flagPaths_tuning
#print axioms flagPaths_control

end Hilbert16.CleanRoom.StageHistory
