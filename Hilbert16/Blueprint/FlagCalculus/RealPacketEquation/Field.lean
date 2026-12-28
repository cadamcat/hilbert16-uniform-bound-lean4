import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `RealSquarePacketSystem.field`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealPacketEquation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Each equation is an actual real packet field on its original domain;
its full data, selected-path supply and independent real analyticity are
retained. Source: 04-calculus.tex:210–220,675–687. -/
def RealSquarePacketSystem.field (S : RealSquarePacketSystem P) (i : Fin q) :
    Elimination.RealPacketField Tag F (n + q) (Fin.append b root) where
  core := S.tuple.core i
  data := S.tuple.data i
  path_supply := S.tuple.path_supply i
  value := fun x => ((S.tuple.core i).realFunction x).re
  analytic := fun x hx =>
    (Complex.reCLM.analyticAt _).comp ((S.tuple.core i).realFunction_analytic x hx)
  actual := by
    intro x hx
    rw [(S.tuple.core i).realFunction_identity x hx]
    apply Complex.ext
    · rfl
    · simpa using S.real_values i x hx
