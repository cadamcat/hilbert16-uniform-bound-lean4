import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalClockSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalRatioSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedInfiniteRatioReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Original terminal suppliers for the infinite residual additive cases -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def ResidualAdditiveBoundaryGoal {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) (words : Finset (List (Fin a))) : Prop :=
  match P.model with
  | .additiveB _ _ =>
      ∃ R : KernelBoundaryReduction P.kernel words sequence,
        (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
        ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R))
  | _ => True

/-- The selected clock cases supply both new leaf headers with the literal
old certificate, state room, working room, sequence and finite words. -/
theorem selected_residual_additive_boundary_supplier
    {a : ℕ} (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ P.kernel.domain)
    (limits : ∀ i : Fin 2,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun q => P.model.clock i (sequence q)) atTop (𝓝 r)) ∨
        Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop))
    (ratioLimit :
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun q => P.model.clock 1 (sequence q) / P.model.clock 0 (sequence q)) atTop (𝓝 r)) ∨
        Tendsto (fun q => P.model.clock 1 (sequence q) / P.model.clock 0 (sequence q)) atTop atTop))
    (words : Finset (List (Fin a))) : ResidualAdditiveBoundaryGoal P sequence words := by
  rcases P with ⟨K, model, library, stateRoom, working⟩
  cases model with
  | layer S C => trivial
  | stable S C => trivial
  | additiveA S C => trivial
  | mixed S C => trivial
  | additiveB S C =>
      change ∃ R : KernelBoundaryReduction K words sequence,
        (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
        ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R))
      rcases primitive_selected_infinite_ratio_reduction_alternative additiveB_finite_ratio_source_reduction
        ⟨K, .additiveB S C, library, stateRoom, working⟩ sequence admitted limits ratioLimit words with
        done | remaining
      · exact done
      · rcases remaining with ⟨hratio, hinner, _⟩
        rcases hinner with large | ⟨r, hr, converges⟩
        · exact additiveB_infinite_ratio_large_inner_source_reduction C stateRoom working
            words sequence admitted large hratio
        · exact additiveB_infinite_ratio_finite_inner_source_reduction C stateRoom working
            words sequence admitted r hr converges hratio

/-- The original system supplies joint clock/ratio selections, old domains,
state/working rooms and its actual finite old-word request internally. -/
theorem original_residual_additive_boundary_suppliers
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (hzero : ∀ q, sequence q ∈ G.zeros) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∀ j ∈ E.usedCalls,
      ResidualAdditiveBoundaryGoal (E.call j).primitive
        (fun q => (E.call j).arguments (S.original extra (sequence (ρ q))))
        (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)) := by
  obtain ⟨σ, hσ, clocks⟩ := terminal_original_call_primary_clock_limits E G sequence hzero
  obtain ⟨τ, hτ, ratios⟩ := terminal_original_call_ratio_limits E G (sequence ∘ σ)
    (fun q => hzero (σ q))
  let ρ := σ ∘ τ
  refine ⟨ρ, hσ.comp hτ, fun j hj => ?_⟩
  apply selected_residual_additive_boundary_supplier
  · exact Hilbert16.TerminalRecords.kernelArgumentRegular_proof E G (sequence ∘ ρ)
      (fun q => hzero (ρ q)) j hj
  · intro i
    exact nonnegative_clock_limit_reindex (clocks j hj i) τ hτ
  · exact ratios j hj

#print axioms selected_residual_additive_boundary_supplier
set_option maxHeartbeats 2000000 in
#print sorries selected_residual_additive_boundary_supplier
#print axioms original_residual_additive_boundary_suppliers
set_option maxHeartbeats 2000000 in
#print sorries original_residual_additive_boundary_suppliers

end Hilbert16.RawPackets
