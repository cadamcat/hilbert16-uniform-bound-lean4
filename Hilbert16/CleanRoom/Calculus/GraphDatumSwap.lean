import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.HistoryDatumSwap
import Hilbert16.CleanRoom.Calculus.InverseGraphContract
import Hilbert16.CleanRoom.Calculus.PulledBackRawsContract
import Hilbert16.CleanRoom.Calculus.SelectedOldOperands
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # The common inverse graph after a replacement of installed root data -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Tag : Type} {m n k q d size : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : StageHistory origin Y B}
  {indices : Fin q → Fin (d + 1)} {reg : Stage.Regular Y indices}
  (datum : PacketData P.core) (paths : PacketPathSupply P.core datum)

/-- After replacing the installed datum, the fixed square and every
later comparison still use the same local determinations and test laws.
Source: `04-calculus.tex:95–109,825–855,927–939`. -/
theorem inverseGraph_replaceRootDatum :
    InverseGraphOnComparisonTubes (H.replaceRootDatum origin datum paths) indices reg ↔
      InverseGraphOnComparisonTubes H indices reg := Iff.rfl

/-- The selected operands still interpret the same finite formulas.
Source: `04-calculus.tex:34–39,1068–1105`. -/
def SelectedOldOperands.replaceRootDatum (old : SelectedOldOperands H size) :
    SelectedOldOperands (H.replaceRootDatum origin datum paths) size where
  formula := old.formula
  interpreted := old.interpreted

/-- The same original raw library and the same graph serve every old
operand after replacing the installed initial datum.
Source: `04-calculus.tex:95–109,1068–1105`. -/
theorem pulledBackRaws_replaceRootDatum :
    PulledBackRawsOnGraph (H.replaceRootDatum origin datum paths) indices reg ↔
      PulledBackRawsOnGraph H indices reg := by
  constructor
  · rintro ⟨room, branch, graph, previous, broadOrder, identify, marking, comparison, reads⟩
    refine ⟨room, branch, graph, previous, broadOrder, identify, marking, comparison, ?_⟩
    intro size old
    exact reads size (old.replaceRootDatum datum paths)
  · rintro ⟨room, branch, graph, previous, broadOrder, identify, marking, comparison, reads⟩
    refine ⟨room, branch, graph, previous, broadOrder, identify, marking, comparison, ?_⟩
    intro size old
    exact reads size ⟨old.formula, old.interpreted⟩

#print axioms inverseGraph_replaceRootDatum
#print axioms pulledBackRaws_replaceRootDatum

end Hilbert16.CleanRoom
