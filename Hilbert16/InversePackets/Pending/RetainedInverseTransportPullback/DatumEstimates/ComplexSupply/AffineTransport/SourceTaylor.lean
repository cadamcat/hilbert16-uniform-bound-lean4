import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Tests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Taylor
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-! # Recovering ordinary Taylor control on the retained affine source -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {m n k : ℕ} {F : FlagSignature m k} {b c : Space n}

/-- Taylor control on a pulled family gives Taylor control on the actual
source family. The inverse change recovers each complete test, while the
common constants and modulus are rescaled by the forward change.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–62,185–241. -/
def affineSourceTaylorControl (L : Space n ≃L[ℝ] Space n)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (first : Fin m) (first_zero : first.val = 0) (M : ℕ)
    (H : OrdinaryTaylorControl (pullControlled b c L A) M) :
    OrdinaryTaylorControl A M := by
  let control := affinePushTaylorControl L (pullControlled b c L A) first first_zero M H
  have hordinary (i : ι) :
      ((pushControlled b c L (pullControlled b c L A)).test i).ordinary =
        (A.test i).ordinary :=
    congrArg (fun T => T.ordinary) (AffineSupply.pushPacketTest_pullPacketTest L (A.test i))
  exact {
    constant := control.constant
    constant_positive := control.constant_positive
    smallJets := control.smallJets
    real_jet_bound := by
      intro i j a ha u hu hforward
      simpa only [hordinary i] using control.real_jet_bound i j a ha u hu hforward
    positive_jet_small := by
      intro w i j a hpos ha u hu hforward hw
      simpa only [hordinary i] using control.positive_jet_small w i j a hpos ha u hu hforward hw
    comparison := by
      intro i sign band j u v hz hforward
      simpa only [hordinary i] using control.comparison i sign band j u v hz hforward }

end Hilbert16.InversePackets.DatumEstimates
