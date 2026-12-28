import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-! # Numerical scalars retained by function bounds -/

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b}

/-- The same source floor, join floor, join weight and reserve survive the
bounded holomorphic function evaluation.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–489,623–652. -/
structure BoundsMetadata {R R' : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {A' : ControlledPacketTests F b R' ι} {E' : ∀ i, PacketEvaluation Q (A'.test i)}
    (B : DifferentiatedPacketBounds A E) (B' : DifferentiatedPacketBounds A' E') : Prop where
  sourcePrecision : B'.sourcePrecision = B.sourcePrecision
  joinPrecision : B'.joinPrecision = B.joinPrecision
  joinWeight : B'.joinWeight = B.joinWeight
  joinReserve : B'.joinReserve = B.joinReserve

end Hilbert16.OrdinaryPacketPackages.FunctionSource
