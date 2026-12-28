import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top

/-!
# `separation_source_envelope`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Sources`, in its own module.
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

/-- Permitted supported cutoff and selected-join costs have one common
integrable spare-cost envelope, independent of every later weight parameter.
Source: 03-separation.tex:379–411,765–794,1357–1374. -/
theorem separation_source_envelope (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) : Nonempty (CoupledSourceEnvelope G) :=
  Hilbert16.PackageProofs.SourceEnvelope.separation_source_envelope_proof G Q
