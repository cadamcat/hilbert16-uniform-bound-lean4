import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitPrimitiveLift

/-!
# `implicitPrimitiveLift`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem}

def implicitPrimitiveLift (S : RealSquarePacketSystem P) (basis : OldImplicitTailBasis S)
    (lift : Tag) : ImplicitPrimitiveLift S basis :=
  (S.context.primitiveLift lift, (fun i => (P.equation i).primitiveLift lift),
    fun i => basis.primitiveLift i lift)
