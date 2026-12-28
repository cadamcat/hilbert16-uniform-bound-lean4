import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
/-!
# Coupled controls with a stronger far threshold

Every field of a quantitative control asks its far threshold only as a hypothesis, so a far
threshold whose readiness implies the old one carries the same controls.
Source: 03-separation.tex:91–112,1335–1374,1380–1392.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The controls `Q` with a far threshold whose readiness implies that of `Q.far`. -/
def CoupledQuantitativeControl.withFar (Q : CoupledQuantitativeControl G)
    (far : CoupledFarThreshold G)
    (stronger : ∀ i u, far.threshold.Ready (A.test i).path u →
      Q.far.threshold.Ready (A.test i).path u) :
    CoupledQuantitativeControl G :=
  { Q with
    far := far
    room_widths := fun i sign j u hu hready =>
      Q.room_widths i sign j u hu (stronger i u hready)
    side_margin := fun i sign j u hu hready =>
      Q.side_margin i sign j u hu (stronger i u hready)
    join_cutoff_loss := fun i sign j hj z hz hready =>
      Q.join_cutoff_loss i sign j hj z hz (stronger i z.re hready) }

theorem CoupledQuantitativeControl.withFar_far (Q : CoupledQuantitativeControl G)
    (far : CoupledFarThreshold G)
    (stronger : ∀ i u, far.threshold.Ready (A.test i).path u →
      Q.far.threshold.Ready (A.test i).path u) :
    (CoupledQuantitativeControl.withFar Q far stronger).far = far :=
  rfl

end Hilbert16.Separation
