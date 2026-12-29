import Hilbert16.Blueprint.FlagCalculus.AdmittedGraphSamples
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary

/-!
# `ImplicitPrimitiveLift`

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

/-- Keep every original primitive determination of the context, square
equations and additional old tails. New graph history is separate. -/
abbrev ImplicitPrimitiveLift (S : RealSquarePacketSystem P) (basis : OldImplicitTailBasis S) :=
  S.context.PrimitiveLift × ((i : Fin q) → (P.equation i).PrimitiveLift) ×
    ((i : basis.Index) → basis.PrimitiveLift i)
