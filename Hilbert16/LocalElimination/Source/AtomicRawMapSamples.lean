import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.PolynomialMapSamples
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.TerminalModels.Pending.TerminalRecipe.AtomicRawCompilation
/-! # Literal residual construction with the local map transport -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.RawPacketCovers
  Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
open scoped Topology

/-- The selected atomic leaves supply the local map transport of every raw residual. -/
def constructAtomicRawCompilationWithSamples {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {P : TerminalAtomicPresentation T}
    (D : TerminalAtomicPacketData P) (samples : ∀ i, MapSampleTransport (D.atomic_eval i).toLoose) :
    {C : AtomicRawCompilation D // ∀ j, Nonempty (MapSampleTransport (C.residual j).evalMap.toLoose)} := by
  let compiled := constructAtomicRawCompilation D
  refine ⟨compiled, fun j => ?_⟩
  let X := literalPacketTuple (atomicLeaf D)
  exact ⟨polynomialMapSamples X (fun i => (D.atomic_eval i).toLoose)
    (P.polynomial j).complex samples⟩

#print axioms constructAtomicRawCompilationWithSamples

end Hilbert16.TerminalModels.TerminalRecipe
