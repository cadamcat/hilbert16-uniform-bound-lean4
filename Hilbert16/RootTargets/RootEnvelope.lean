import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootFamily
/-
An empty source family has a trivial integrable envelope.

No index precedes the first band, so each packet source is indexed by the
empty type. The double-exponential and spare-cost comparisons are vacuous,
and any positive constants satisfy them.
Source: 03-separation.tex:174–205,765–794.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The first-band source envelope. Every source index is empty. -/
def rootSourceEnvelope
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    {p : Fin m} (hp : p.val = 0)
    (B : DifferentiatedPacketBounds A E)
    (U : FirstBandUniformData A E B) :
    CoupledSourceEnvelope (rootCoupledFamily A E hp U.raw_root B) where
  far := (rootQuantitativeControl A E hp B U).far
  costConstant := 1
  costConstant_positive := zero_lt_one
  amplitude := 1
  amplitude_positive := zero_lt_one
  double_exponential := by
    intro _i _sign q
    exact nomatch q
  spare_cost := by
    intro _i _sign q
    exact nomatch q

#print axioms rootSourceEnvelope

end Hilbert16.RootTargets
