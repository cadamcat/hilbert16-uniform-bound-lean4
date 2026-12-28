import Hilbert16.Blueprint.FlagCalculus.AdmittedGraphSamples
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `OldImplicitTailLibrary.childIndex_start`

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

theorem OldImplicitTailLibrary.childIndex_start {tails : AmbientCoefficientTails S}
    {basis : OldImplicitTailBasis S} (L : OldImplicitTailLibrary S tails basis)
    (i : L.Index) (band : Fin m) (hstart : L.start i = band.castSucc) (a : ℝ) :
    L.start (L.childIndex i band hstart a) = owningTailStart band :=
  L.coefficient_start _ _ _ _ _
