import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticLifts
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticRaw
import Hilbert16.CleanRoom.AnalyticTerminal
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageArray
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
/-! # The common analytic atlas on the independent chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))

/-- The selected original tuple supplies the central representatives,
all the prefix functions and the finite signed coefficient rule on
one chart. Source: `04-calculus.tex:95–109,128–134,245–285,623–652`. -/
def analyticAtlas (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i)) :
    PacketAtlas Tag G N c where
  tree := H.analyticTree ok adm laws
  raw := H.analyticRaw ok adm laws
  raw_independent := H.analyticRaw_independent ok adm laws
  central := H.analyticCentral ok adm
  central_holomorphic := H.central_holomorphic ok adm
  root_coverage := by
    intro sign
    rw [H.analyticRaw_root ok adm laws sign]
    exact H.root_coverage ok adm sign
  root_identity := by
    intro sign
    rw [H.analyticRaw_root ok adm laws sign]
    exact H.root_identity ok adm sign
  coefficient := H.terminalCoefficient ok adm
  terminal_identity := by
    intro sign ν
    rw [H.analyticRaw_leaf ok adm laws sign ν]
    intro r x _ _
    rfl
  absent_raw := fun sign j α v miss r x _ =>
    H.analyticRaw_absent ok adm laws sign j α v miss r x

theorem analyticAtlas_series : (H.analyticAtlas ok adm laws).tree.array = H.analyticSeries ok adm :=
  rfl

theorem analyticAtlas_positive : (H.analyticAtlas ok adm laws).tree.array.IsPositive :=
  H.analyticSeries_positive ok adm

#print axioms analyticAtlas
#print axioms analyticAtlas_series
#print axioms analyticAtlas_positive

end Hilbert16.CleanRoom.RawStack
