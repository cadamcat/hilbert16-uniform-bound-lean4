import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The width derivative on a retested one-residual chain

The numerical chain fixes its unit edges and terminal residual.
The retained rows and actual added-row germs are read on the
same retested real chart. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:100–175`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W : Endpoint source}

/-- The actual one-residual derivative test at the selected reference
inputs. The logarithmic derivative of the positive width has eventual
absolute value at least one half in its sole added input. -/
def ChainSensitivity (R : FloorPlan W) : Prop :=
  ∀ {U : Type} {Y : Fin (W.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
    (p : Retention W H.endpoint) (s : ℕ → ℕ),
    p.chronological s →
    (∃ (g : Retention W.first H.endpoint.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) →
    p.node = R.extension.oldNode → p.free = R.free → p.ordinary = R.extension.retainedOrdinary →
    R.addedRows (Y 0).core → R.width.Regular H.endpoint →
    ∀ ξ ∉ range p.position, ∀ᶠ a in atTop,
      R.width.current H.endpoint (B.point a) / 2 ≤
        |fderiv ℝ (R.width.current H.endpoint) (B.point a) (Pi.single ξ 1)|

end Hilbert16.CleanRoom.FloorPlan
