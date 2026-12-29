import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.InterpolationTests
/-!
# Actual old packet evaluations on interpolated trial inputs

Finite lower-jet interpolation supplies ordinary input functions. The old
chart must also realize those functions with their prescribed local lifted
germs. This access condition retains actual controlled families and full
packet evaluations; it is separate from estimates on evaluations already
supplied by a finite packet request.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

def packetRealSourcePath {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (u : ℝ) : Space (n + k) :=
  Fin.append (T.ordinary.real_reference u) (fun j => (Complex.exp (T.path.freeLog u j)).re)

end Hilbert16.Blueprint
