import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.ZeroTargets.AnalyticDepth

/-!
# `coupled_growth_propagation`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Sources`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter MeasureTheory
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

namespace Packages

end Packages

/-- Propagation of the raw growth bound through the already isolated inner
joins at every coupling depth, retaining the exceptional term and the
side/safe-column improvements. Only the first-band case,
`Packages.separation_coupled_growth`, is used by the main theorem.
Source: 03-separation.tex:435–500,1376–1394. -/
theorem coupled_growth_propagation (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) :
    Nonempty (CoupledGrowth G) ∧ Nonempty (CoupledProxyGrowth G B) := by apply @_root_.Hilbert16.Blueprint.coupled_growth_propagation_proof <;> assumption
