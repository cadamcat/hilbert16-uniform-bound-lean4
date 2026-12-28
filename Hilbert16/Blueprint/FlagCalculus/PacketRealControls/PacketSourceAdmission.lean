import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealSubrooms
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `PacketSourceAdmission`

One declaration of `Hilbert16.Blueprint.FlagCalculus.PacketRealControls`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}

/-- The given real test paths eventually stay in the actual source.
Cofinality of target points does not assert this full-forward condition.
Source: 04-calculus.tex:675–687,847–855. -/
def PacketSourceAdmission {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {O : PacketRequest m n k b} {ι : Type} (U : Set (Space (n + k)))
    (A : ControlledPacketTests F b O ι) : Prop :=
  ∀ i, ∃ start : ℝ, ∀ u, start < u → packetRealSourcePath (A.test i) u ∈ U
