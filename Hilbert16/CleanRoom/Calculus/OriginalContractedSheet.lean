import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.HistoryComparison
import Hilbert16.CleanRoom.Calculus.HistoryResidual
import Hilbert16.CleanRoom.Calculus.OverlappingTubes
/-! # Contracted sheets of the original comparison equations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}
  {problem : RealRegularImplicitProblem (n + k) q} {branch : RealOrdinaryBranch problem}
  {R : PacketRequest m n k b} {test : PacketTest F n b R}
  {oldDemand : Fin q → PacketRequest m (n + q) k (Fin.append b u)}
  {previousOrder broadOrder N : ℕ} {broadConstant : ℝ} {sign : Bool} {band : Fin m} {z : ℂ}
  {V : HistoryComparison problem branch test oldDemand previousOrder broadOrder N broadConstant sign band z
    (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩)}

/-- The piecewise residual supplies the narrow root of the literal old
square. Its broad room is paid at the original composite Taylor center.
The local sheet preserves the old lift on the same independent germ.
Source: `04-calculus.tex:839–939,998–1004`. -/
theorem HistoryResidual.originalContractedSheet (W : HistoryResidual V) :
    ∃ (root : ComplexTubeRoot V.trial) (sheet : TestedSheet P sign band (test.input z)),
      sheet.lift = V.chart.lift ∧ sheet.graph = root.value ∧
      sheet.domain ⊆ V.equation.sourceDomain ∧
      ‖root.value (test.input z) - branchTaylor branch.value test (broadOrder - 1) z‖ ≤
        broadConstant * |z.im| ^ broadOrder := by
  obtain ⟨root⟩ := W.roots
  obtain ⟨sheet, marked, graph, room⟩ := local_complex_tube_tested_sheet root V.chart.toLocalTubeChart V.source
  refine ⟨root, sheet, marked, graph, room, ?_⟩
  apply contractedRoot_in_broad root V.source
  rw [V.height]
  exact V.narrow_in_broad

#print axioms HistoryResidual.originalContractedSheet

end Hilbert16.CleanRoom
