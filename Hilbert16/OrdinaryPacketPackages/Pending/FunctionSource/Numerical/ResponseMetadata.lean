import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Numerical.BoundsMetadata
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Retype
/-! # Numerical and geometric metadata of a function response -/

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Numerical bounds and the actual parent geometry retained by one function
response. Both starts and every collar width are those of the same parent.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–158,407–489,623–652. -/
structure ResponseMetadata (I : Input n b) (P : RealPacketField Tag F n b)
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (I.plan P R).working ι}
    {E : ∀ i, PacketFlagEvaluation (I.core P) (A.test i)}
    (base : FlagPacketResponse (retypeFamily A) (fun i => flagToCore (E i)))
    (output : FlagPacketResponse A E) : Prop where
  bounds : BoundsMetadata base.bounds output.bounds
  path : ∀ i, (output.family.test i).path = (base.family.test i).path
  geometry : ∀ i, HEq (output.family.test i).geometry (base.family.test i).geometry
  side_weight : ∀ i, (output.family.test i).geometry.sideWeight =
    (base.family.test i).geometry.sideWeight
  side_power : ∀ i, (output.family.test i).geometry.sidePower =
    (base.family.test i).geometry.sidePower
  epsilon : ∀ i j, (output.family.test i).geometry.epsilon j =
    (base.family.test i).geometry.epsilon j
  start : ∀ i sign j, ((output.family.test i).geometry.room sign j).start =
    ((base.family.test i).geometry.room sign j).start
  collarWidth : ∀ i sign j u, ((output.family.test i).geometry.room sign j).collarWidth u =
    ((base.family.test i).geometry.room sign j).collarWidth u

end Hilbert16.OrdinaryPacketPackages.FunctionSource
