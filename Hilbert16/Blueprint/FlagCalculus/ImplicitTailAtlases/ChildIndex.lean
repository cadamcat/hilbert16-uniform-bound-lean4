import Hilbert16.Blueprint.FlagCalculus.AdmittedGraphSamples
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `OldImplicitTailLibrary.childIndex`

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

/-- The next old entry is the exact finite Taylor coefficient at the
first unextracted owning coordinate. -/
def OldImplicitTailLibrary.childIndex {tails : AmbientCoefficientTails S}
    {basis : OldImplicitTailBasis S} (L : OldImplicitTailLibrary S tails basis)
    (i : L.Index) (band : Fin m) (hstart : L.start i = band.castSucc) (a : ℝ) : L.Index :=
  L.coefficientIndex i band 0 (by
    refine ⟨?_, fun _ _ => rfl⟩
    exact (congrArg Fin.val hstart).le) a
