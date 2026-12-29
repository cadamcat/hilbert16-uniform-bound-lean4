import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.RawFormula
/-! # The limiting tuple on the actual analytic operand packets -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

theorem zero_representative (Q : RealPacketField Tag G N c) (sign : Bool) :
    (Q.core.coefficient sign 0).value (fun j => (c j : ℂ)) =
      Germ.value ((Q.core.tree.array sign).coeff 0 : Germ (𝓝 c) ℂ) := by
  have eq := congrArg (fun g : Germ (𝓝 c) ℂ => Germ.value g)
    (Q.core.coefficient sign 0).coefficient_germ
  exact eq.trans (congrArg (fun ν =>
    Germ.value ((Q.core.tree.array sign).coeff ν : Germ (𝓝 c) ℂ)) (exponentOfCoordinates_zero M))

namespace RawStack

variable (H : RawStack source Y B)

end RawStack
end Hilbert16.CleanRoom
