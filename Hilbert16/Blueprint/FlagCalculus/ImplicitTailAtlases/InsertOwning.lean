import Hilbert16.Blueprint.FlagCalculus.AdmittedGraphSamples
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `PacketLabel.insertOwning`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem}

/-- Insert the already extracted owning exponent into a later tail label. -/
def PacketLabel.insertOwning (band : Fin m) (a : ℝ) (α : PacketLabel m) : PacketLabel m :=
  ⟨α.1, fun j => if j.val = band.val then a else α.2 j⟩
