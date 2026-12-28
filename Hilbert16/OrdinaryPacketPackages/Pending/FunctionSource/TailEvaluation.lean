import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Map
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
/-! # Retained background-tail evaluations on ordinary function inputs -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

def tailEvaluation (P : RealPacketField Tag F n b) (I : Input n b)
    {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T)
    {start : Fin (m + 1)} {V : LaterTailAtlas Tag F n b start}
    (L : LaterTailEvaluation V E) :
    LaterTailEvaluation V (I.overlayEvaluation P hPO E) where
  domain := L.domain
  domain_open := L.domain_open
  coverageThreshold := L.coverageThreshold
  coverage_ready := L.coverage_ready
  raw := L.raw
  lift := L.lift
  requested := fun sign l α htail hlabel _ hz =>
    let h := PacketRequest.overlay_refines_right ((I.refines R).trans hPO)
    L.requested sign l α htail (h.1 hlabel)
      ⟨T.ownerRegion_weaken_subset h sign l .band hz.1, hz.2⟩
  domain_uses := fun u hu hbg hl ho _ hz =>
    let h := PacketRequest.overlay_refines_right ((I.refines R).trans hPO)
    L.domain_uses u (h.2.2.2.1 u hu) hbg hl ho
      ⟨T.ownerRegion_weaken_subset h u.sign u.owner u.region hz.1, hz.2⟩

def tailTransition (P : RealPacketField Tag F n b) (I : Input n b)
    {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O)
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (E : ∀ i, PacketEvaluation P.core (A.test i))
    {start : Fin (m + 1)} {V : LaterTailAtlas Tag F n b start}
    (L : ∀ i, LaterTailEvaluation V (E i))
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (Q : LaterTailTransition V A E L t H K) :
    LaterTailTransition V (I.overlayFamily hPO A)
      (fun i => I.overlayEvaluation P hPO (E i))
      (fun i => tailEvaluation P I hPO (E i) (L i)) t H K where
  truncation := Q.truncation
  remainder := Q.remainder
  local_remainder := fun i z hz =>
    let h := PacketRequest.overlay_refines_right ((I.refines R).trans hPO)
    Q.local_remainder i z
      ⟨(A.test i).ownerRegion_weaken_subset h t.sign t.band .fringe hz.1, hz.2⟩
  estimate := fun i word hw z hz =>
    let h := PacketRequest.overlay_refines_right ((I.refines R).trans hPO)
    Q.estimate i word (h.2.2.1 hw) z
      ⟨(A.test i).ownerRegion_weaken_subset h t.sign t.band .fringe hz.1, hz.2⟩

end Hilbert16.OrdinaryPacketPackages.FunctionSource
