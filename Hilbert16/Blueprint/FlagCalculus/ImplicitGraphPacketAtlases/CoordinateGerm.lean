import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.AdmittedGraphSamples
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `OrdinaryImplicitLimit.coordinateGerm`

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

/-- The actual ordinary germ of a solved coordinate on the limiting
regular graph. It is a germ, not its value at the base point. -/
def OrdinaryImplicitLimit.coordinateGerm (L : OrdinaryImplicitLimit P) (i : Fin q) :
    ComplexOrdinaryGerm b :=
  ComplexOrdinaryGerm.ofFun (fun t => (L.realInput t (Fin.natAdd n i) : ℂ))
    (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp
      (((ContinuousLinearMap.proj (Fin.natAdd n i) : Space (n + q) →L[ℝ] ℝ).analyticAt _).comp
        L.real_analytic))
